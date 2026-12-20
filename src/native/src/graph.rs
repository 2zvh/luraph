use std::collections::HashMap;

const MISSING: u32 = u32::MAX;

#[derive(Eq, Hash, PartialEq)]
enum Signature {
    Terminal,
    One(u32),
    Two(u32, u32),
    Many(Box<[u32]>),
}

#[derive(Default)]
struct Split {
    signed: usize,
    largest: usize,
    largest_size: usize,
    keep: bool,
}

fn signature(successors: &[u32], classes: &[u32]) -> Signature {
    let class = |node: u32| classes.get(node as usize).copied().unwrap_or(MISSING);
    match successors {
        [] => Signature::Terminal,
        [a] => Signature::One(class(*a)),
        [a, b] => Signature::Two(class(*a), class(*b)),
        many => Signature::Many(many.iter().copied().map(class).collect()),
    }
}

/// Splits classes until the nodes of each have successors in the same classes.
pub fn refine(classes: &mut [u32], offsets: &[u32], edges: &[u32]) {
    let count = classes.len();
    let mut predecessors = vec![Vec::new(); count];
    for from in 0..count {
        for &to in &edges[offsets[from] as usize..offsets[from + 1] as usize] {
            if to != MISSING {
                predecessors[to as usize].push(from);
            }
        }
    }
    let mut sizes = vec![0usize; classes.iter().copied().max().unwrap_or(0) as usize + 1];
    for &class in classes.iter() {
        sizes[class as usize] += 1;
    }

    let mut work: Vec<_> = (0..count).collect();
    let mut next = Vec::new();
    let mut queued = vec![false; count];
    let mut index = HashMap::new();
    let mut groups: Vec<(usize, Vec<usize>)> = Vec::new();
    let mut splits = Vec::new();
    splits.resize_with(sizes.len(), Split::default);
    let mut touched = Vec::new();
    while !work.is_empty() {
        // All signatures in a round see exactly the same set of class IDs.
        for &node in &work {
            queued[node] = false;
            let class = classes[node] as usize;
            let successors = &edges[offsets[node] as usize..offsets[node + 1] as usize];
            let group = *index
                .entry((class, signature(successors, classes)))
                .or_insert_with(|| {
                    groups.push((class, Vec::new()));
                    groups.len() - 1
                });
            groups[group].1.push(node);
        }
        for (group, (class, nodes)) in groups.iter().enumerate() {
            let split = &mut splits[*class];
            if split.signed == 0 {
                touched.push(*class);
            }
            split.signed += nodes.len();
            if nodes.len() > split.largest_size {
                split.largest = group;
                split.largest_size = nodes.len();
            }
        }
        for &class in &touched {
            let split = &mut splits[class];
            // With all members signed, retain the largest group to avoid
            // invalidating predecessors of a large class after a small split.
            split.keep = split.signed == sizes[class];
        }
        for (group, (class, nodes)) in groups.drain(..).enumerate() {
            let split = &splits[class];
            if split.keep && split.largest == group {
                continue;
            }
            sizes[class] -= nodes.len();
            let replacement = sizes.len() as u32;
            sizes.push(nodes.len());
            splits.push(Split::default());
            for node in nodes {
                classes[node] = replacement;
                for &predecessor in &predecessors[node] {
                    if !queued[predecessor] {
                        queued[predecessor] = true;
                        next.push(predecessor);
                    }
                }
            }
        }
        for class in touched.drain(..) {
            splits[class] = Split::default();
        }
        index.clear();
        work.clear();
        std::mem::swap(&mut work, &mut next);
    }
}

/// Refines each class by its ordered successor classes. The input layout is
/// node count, edge count, classes, CSR offsets, then CSR targets. Classes
/// are replaced in place.
///
/// # Safety
///
/// The caller owns an aligned array of len initialized u32 values and
/// grants exclusive use of that array for the duration of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn luraph_refine_v1(words: *mut u32, len: usize) -> i32 {
    if words.is_null() || len < 3 || len > (isize::MAX as usize) / std::mem::size_of::<u32>() {
        return 1;
    }
    let words = unsafe { std::slice::from_raw_parts_mut(words, len) };
    let count = words[0] as usize;
    let edge_count = words[1] as usize;
    if count
        .checked_mul(2)
        .and_then(|size| size.checked_add(3))
        .and_then(|size| size.checked_add(edge_count))
        != Some(len)
    {
        return 1;
    }
    let (classes, graph) = words[2..].split_at_mut(count);
    let (offsets, edges) = graph.split_at(count + 1);
    if offsets[0] != 0
        || offsets[count] as usize != edge_count
        || offsets.windows(2).any(|pair| pair[0] > pair[1])
        || edges
            .iter()
            .any(|&target| target != MISSING && target as usize >= count)
        || classes.iter().any(|&class| class as usize >= count)
    {
        return 1;
    }
    refine(classes, offsets, edges);
    0
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    fn reference(colors: &[u32], offsets: &[u32], edges: &[u32]) -> Vec<u32> {
        let mut colors = colors.to_vec();
        loop {
            let mut groups = HashMap::new();
            let next: Vec<_> = colors
                .iter()
                .enumerate()
                .map(|(node, &color)| {
                    let signature = signature(
                        &edges[offsets[node] as usize..offsets[node + 1] as usize],
                        &colors,
                    );
                    let id = groups.len() as u32;
                    *groups.entry((color, signature)).or_insert(id)
                })
                .collect();
            if colors.iter().copied().collect::<HashSet<_>>().len() == groups.len() {
                return next;
            }
            colors = next;
        }
    }

    #[test]
    fn matches_full_partition_refinement() {
        let mut seed = 113u32;
        let mut next = || {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            seed ^ (seed >> 11)
        };
        for _ in 0..250 {
            let count = 4 + (next() % 64) as usize;
            let mut classes: Vec<_> = (0..count)
                .map(|index| (next() % 3).min(index as u32))
                .collect();
            let mut offsets = vec![0];
            let mut edges = Vec::new();
            for _ in 0..count {
                for _ in 0..(next() % 4) {
                    let to = next() % (count as u32 + 1);
                    edges.push(if to as usize == count { MISSING } else { to });
                }
                offsets.push(edges.len() as u32);
            }
            let expected = reference(&classes, &offsets, &edges);
            refine(&mut classes, &offsets, &edges);
            for a in 0..count {
                for b in 0..count {
                    assert_eq!(classes[a] == classes[b], expected[a] == expected[b]);
                }
            }
        }
    }
}
