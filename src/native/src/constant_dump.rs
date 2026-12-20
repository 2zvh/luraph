use anyhow::{Context, Result, bail};
use serde_json::{Map, Value, json};
use std::collections::{BTreeSet, HashMap, HashSet};

fn tables(dump: &Value) -> Result<&Map<String, Value>> {
    dump["tables"]
        .as_object()
        .context("capture has no table map")
}

fn overrides(dump: &Value) -> impl Iterator<Item = (&str, &Value)> {
    dump["overrides"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|entry| Some((entry.get(0)?.as_str()?, entry.get(1)?)))
}

fn fingerprint(tables: &Map<String, Value>, max: u64) -> HashMap<&str, (usize, usize)> {
    let length = |field: &Value| field.as_array().map_or(0, Vec::len);
    tables
        .iter()
        .filter(|(tid, _)| tid.parse::<u64>().is_ok_and(|tid| tid <= max))
        .map(|(tid, table)| (tid.as_str(), (length(&table["arr"]), length(&table["kv"]))))
        .collect()
}

fn reference(value: &Value) -> Option<u64> {
    value
        .as_object()
        .filter(|dict| dict.len() == 1)
        .and_then(|dict| dict.get("t"))
        .and_then(Value::as_u64)
}

fn references(value: &Value, visit: &mut impl FnMut(u64)) {
    if let Some(tid) = reference(value) {
        visit(tid);
        return;
    }
    match value {
        Value::Array(values) => values.iter().for_each(|value| references(value, visit)),
        Value::Object(values) => values.values().for_each(|value| references(value, visit)),
        _ => {}
    }
}

fn remap(value: &mut Value, ids: &HashMap<u64, u64>) {
    if let Some(next) = reference(value).and_then(|tid| ids.get(&tid)) {
        value["t"] = (*next).into();
        return;
    }
    match value {
        Value::Array(values) => values.iter_mut().for_each(|value| remap(value, ids)),
        Value::Object(values) => values.values_mut().for_each(|value| remap(value, ids)),
        _ => {}
    }
}

pub struct Merge {
    base: Value,
    max_base: u64,
    next: u64,
    present: HashSet<String>,
}

impl Merge {
    pub fn new(mut base: Value) -> Result<Self> {
        let max_base = tables(&base)?
            .keys()
            .map(|tid| tid.parse::<u64>())
            .collect::<Result<Vec<_>, _>>()?
            .into_iter()
            .max()
            .context("empty base table map")?;
        let present = overrides(&base).map(|(path, _)| path.to_owned()).collect();
        if base.get("overrides").is_none() {
            base["overrides"] = json!([]);
        }
        if !base["overrides"].is_array() {
            bail!("capture overrides must be an array");
        }
        Ok(Self {
            base,
            max_base,
            next: max_base,
            present,
        })
    }

    pub fn has(&self, path: &str) -> bool {
        self.present.contains(path)
    }

    pub fn subset(&mut self, subset: &Value) -> Result<usize> {
        let sub = tables(subset)?;
        if fingerprint(sub, self.max_base) != fingerprint(tables(&self.base)?, self.max_base) {
            progress!(
                "[!]   merge: a subset's base region diverged (fresh re-trace?); skipping it"
            );
            return Ok(0);
        }
        let mut added = 0;
        for (path, value) in overrides(subset) {
            if self.present.contains(path) {
                continue;
            }
            let mut frontier = Vec::new();
            references(value, &mut |tid| {
                if tid > self.max_base {
                    frontier.push(tid);
                }
            });
            let mut closure = BTreeSet::new();
            let mut missing = false;
            while let Some(tid) = frontier.pop() {
                if !closure.insert(tid) {
                    continue;
                }
                let Some(table) = sub.get(&tid.to_string()) else {
                    missing = true;
                    break;
                };
                for key in ["arr", "kv"] {
                    references(&table[key], &mut |ref_tid| {
                        if ref_tid > self.max_base {
                            frontier.push(ref_tid);
                        }
                    });
                }
            }
            if missing {
                continue;
            }
            let next = self
                .next
                .checked_add(closure.len() as u64)
                .context("table ID overflow")?;
            let ids: HashMap<_, _> = closure
                .iter()
                .copied()
                .zip((self.next..next).map(|id| id + 1))
                .collect();
            self.next = next;
            let base = self.base["tables"].as_object_mut().unwrap();
            for tid in closure {
                let mut table = sub[&tid.to_string()].clone();
                for key in ["arr", "kv"] {
                    if let Some(entries) = table.get_mut(key) {
                        remap(entries, &ids);
                    }
                }
                base.insert(ids[&tid].to_string(), table);
            }
            let mut value = value.clone();
            remap(&mut value, &ids);
            self.base["overrides"]
                .as_array_mut()
                .unwrap()
                .push(json!([path, value]));
            self.present.insert(path.to_owned());
            added += 1;
        }
        Ok(added)
    }

    pub fn finish(self) -> Value {
        self.base
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn merges_cycles_with_stable_refs_and_skips_missing_tables() {
        let mut merge = Merge::new(json!({"tables":{"1":{"arr":[],"kv":[]}}})).unwrap();
        let dump = json!({
            "tables": {
                "1": {"arr":[],"kv":[]},
                "8": {"arr":[{"t":9},{"t":1}],"kv":[]},
                "9": {"arr":[{"t":8}],"kv":[]}
            },
            "overrides":[["a",{"t":8}],["b",{"t":11}],["c",false]]
        });
        assert_eq!(merge.subset(&dump).unwrap(), 2);
        assert_eq!(merge.subset(&dump).unwrap(), 0);
        let base = merge.finish();
        assert_eq!(base["overrides"], json!([["a",{"t":2}],["c",false]]));
        assert_eq!(base["tables"]["2"]["arr"], json!([{"t":3},{"t":1}]));
        assert_eq!(base["tables"]["3"]["arr"], json!([{"t":2}]));
    }
}
