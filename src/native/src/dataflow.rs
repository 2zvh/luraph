use std::collections::VecDeque;

/// Header: block count, register count, direction, and edge count. It is
/// followed by successor CSR, generation masks, kill masks, and result space.
/// Direction zero computes live-out. Direction one computes open-in.
///
/// # Safety
///
/// The caller grants exclusive access to an aligned array of len initialized
/// u32 values for the duration of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn luraph_dataflow_v1(words: *mut u32, len: usize) -> i32 {
    if words.is_null() || len < 6 || len > (isize::MAX as usize) / size_of::<u32>() {
        return 1;
    }
    let words = unsafe { std::slice::from_raw_parts_mut(words, len) };
    let count = words[0] as usize;
    let stride = (words[1] as usize).div_ceil(32);
    let forward = words[2] == 1;
    let edge_count = words[3] as usize;
    let Some(mask_count) = count.checked_mul(stride) else {
        return 1;
    };
    if count == 0
        || stride == 0
        || words[2] > 1
        || mask_count > 2_000_000
        || mask_count
            .checked_mul(3)
            .and_then(|size| size.checked_add(count))
            .and_then(|size| size.checked_add(5))
            .and_then(|size| size.checked_add(edge_count))
            != Some(len)
    {
        return 1;
    }
    let (offsets, rest) = words[4..].split_at_mut(count + 1);
    let (edges, rest) = rest.split_at_mut(edge_count);
    let (generated, rest) = rest.split_at_mut(mask_count);
    let (killed, result) = rest.split_at_mut(mask_count);
    if offsets[0] != 0
        || offsets[count] as usize != edge_count
        || offsets.windows(2).any(|window| window[0] > window[1])
        || edges.iter().any(|&node| node as usize >= count)
    {
        return 1;
    }
    solve(forward, (offsets, edges), generated, killed, result);
    0
}

/// Solves gen/kill equations over sets of `result.len() / node count` words.
/// `result` gets what reaches each node: from its predecessors when forward,
/// else from its successors.
pub fn solve(
    forward: bool,
    (offsets, edges): (&[u32], &[u32]),
    generated: &[u32],
    killed: &[u32],
    result: &mut [u32],
) {
    let count = offsets.len() - 1;
    let stride = result.len() / count;
    let mut predecessors = vec![Vec::new(); count];
    for node in 0..count {
        for &target in row(offsets, edges, node) {
            predecessors[target as usize].push(node as u32);
        }
    }
    let mut states = vec![0; result.len()];
    let mut queued = vec![true; count];
    let mut work: VecDeque<_> = (0..count).collect();
    if !forward {
        work.make_contiguous().reverse();
    }
    while let Some(node) = work.pop_front() {
        queued[node] = false;
        let successors = row(offsets, edges, node);
        let (inputs, users) = if forward {
            (predecessors[node].as_slice(), successors)
        } else {
            (successors, predecessors[node].as_slice())
        };
        let start = node * stride;
        let joined = &mut result[start..start + stride];
        joined.fill(0);
        for &input in inputs {
            let source = input as usize * stride;
            for (word, source) in joined.iter_mut().zip(&states[source..source + stride]) {
                *word |= source;
            }
        }
        let mut changed = false;
        for (i, mask) in joined.iter().enumerate() {
            let slot = start + i;
            let next = (mask & !killed[slot]) | generated[slot];
            changed |= states[slot] != next;
            states[slot] = next;
        }
        if changed {
            for &user in users {
                let user = user as usize;
                if !queued[user] {
                    queued[user] = true;
                    work.push_back(user);
                }
            }
        }
    }
}

fn row<'a>(offsets: &[u32], edges: &'a [u32], node: usize) -> &'a [u32] {
    &edges[offsets[node] as usize..offsets[node + 1] as usize]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(direction: u32, generated: [u32; 6], killed: [u32; 6]) -> [u32; 6] {
        let mut words = vec![
            3, 33, direction, 3, // Two mask words for 33 registers.
            0, 1, 2, 3, // Successor offsets.
            1, 2, 1, // 0 -> 1 -> 2, with an edge from 2 back to 1.
        ];
        words.extend(generated);
        words.extend(killed);
        let result = words.len();
        words.extend([0; 6]);
        let status = unsafe { luraph_dataflow_v1(words.as_mut_ptr(), words.len()) };
        assert_eq!(status, 0);
        words[result..].try_into().unwrap()
    }

    #[test]
    fn forward_and_backward_through_a_cycle() {
        assert_eq!(
            run(0, [0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0]),
            [0, 0, 0, 1, 0, 0],
        );
        assert_eq!(
            run(1, [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0]),
            [0, 0, 0, 1, 0, 0],
        );
    }
}
