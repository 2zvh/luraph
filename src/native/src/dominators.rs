use std::cmp::Ordering;

const MISSING: u32 = u32::MAX;

fn row<'a>(offsets: &[u32], edges: &'a [u32], node: usize) -> &'a [u32] {
    &edges[offsets[node] as usize..offsets[node + 1] as usize]
}

fn rpo(offsets: &[u32], edges: &[u32], entry: u32) -> Vec<u32> {
    let mut order = Vec::new();
    let mut seen = vec![false; offsets.len() - 1];
    let mut stack = vec![(entry, 0)];
    seen[entry as usize] = true;
    while let Some((node, next)) = stack.last_mut() {
        if let Some(&target) = row(offsets, edges, *node as usize).get(*next) {
            *next += 1;
            let slot = &mut seen[target as usize];
            if !*slot {
                *slot = true;
                stack.push((target, 0));
            }
        } else {
            order.push(stack.pop().unwrap().0);
        }
    }
    order.reverse();
    order
}

fn intersect(mut a: u32, mut b: u32, dom: &[u32], ranks: &[u32]) -> u32 {
    loop {
        match ranks[a as usize].cmp(&ranks[b as usize]) {
            Ordering::Equal => return a,
            Ordering::Greater => a = dom[a as usize],
            Ordering::Less => b = dom[b as usize],
        }
    }
}

pub fn solve(
    entry: u32,
    successors: (&[u32], &[u32]),
    predecessors: (&[u32], &[u32]),
    dom: &mut [u32],
    ranks: &mut [u32],
) {
    let (succ_offsets, succ) = successors;
    let (pred_offsets, pred) = predecessors;
    let order = rpo(succ_offsets, succ, entry);
    dom.fill(MISSING);
    ranks.fill(MISSING);
    for (rank, &node) in order.iter().enumerate() {
        ranks[node as usize] = rank as u32;
    }
    dom[entry as usize] = entry;
    let mut changed = true;
    while changed {
        changed = false;
        for &node in &order[1..] {
            let mut new = MISSING;
            for &p in row(pred_offsets, pred, node as usize) {
                if dom[p as usize] == MISSING {
                    continue;
                }
                new = if new == MISSING {
                    p
                } else {
                    intersect(p, new, dom, ranks)
                };
            }
            if new != MISSING && new != dom[node as usize] {
                dom[node as usize] = new;
                changed = true;
            }
        }
    }
}

fn valid(offsets: &[u32], edges: &[u32], count: usize) -> bool {
    offsets[0] == 0
        && offsets[count] as usize == edges.len()
        && offsets.windows(2).all(|pair| pair[0] <= pair[1])
        && edges.iter().all(|&node| (node as usize) < count)
}

/// The input is the node count, entry, two edge counts, successor CSR,
/// predecessor CSR, and space for one immediate dominator and rank per node.
/// Unreachable nodes have u32::MAX in both result arrays.
///
/// # Safety
///
/// The caller owns an aligned array of len initialized u32 values and
/// grants exclusive use of that array for the duration of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn luraph_dominators_v1(words: *mut u32, len: usize) -> i32 {
    if words.is_null() || len < 6 || len > (isize::MAX as usize) / std::mem::size_of::<u32>() {
        return 1;
    }
    let words = unsafe { std::slice::from_raw_parts_mut(words, len) };
    let count = words[0] as usize;
    let entry = words[1];
    let succ_count = words[2] as usize;
    let pred_count = words[3] as usize;
    if entry as usize >= count
        || count
            .checked_mul(4)
            .and_then(|size| size.checked_add(6))
            .and_then(|size| size.checked_add(succ_count))
            .and_then(|size| size.checked_add(pred_count))
            != Some(len)
    {
        return 1;
    }
    let (succ_offsets, rest) = words[4..].split_at_mut(count + 1);
    let (succ, rest) = rest.split_at_mut(succ_count);
    let (pred_offsets, rest) = rest.split_at_mut(count + 1);
    let (pred, rest) = rest.split_at_mut(pred_count);
    let (dom, ranks) = rest.split_at_mut(count);
    if !valid(succ_offsets, succ, count) || !valid(pred_offsets, pred, count) {
        return 1;
    }
    solve(
        entry,
        (succ_offsets, succ),
        (pred_offsets, pred),
        dom,
        ranks,
    );
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diamond_loop_and_unreachable_block() {
        let mut dom = [0; 6];
        let mut ranks = [0; 6];
        solve(
            0,
            (&[0, 2, 3, 4, 6, 6, 6], &[1, 2, 3, 3, 1, 4]),
            (&[0, 0, 2, 3, 5, 6, 6], &[0, 3, 0, 1, 2, 3]),
            &mut dom,
            &mut ranks,
        );
        assert_eq!(dom, [0, 0, 0, 0, 3, MISSING]);
        assert_eq!(ranks, [0, 2, 1, 3, 4, MISSING]);
    }
}
