use serde::Deserialize;
use serde_json::{Map, Value};
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq)]
pub enum Scalar {
    Nil,
    Bool(bool),
    Number(f64),
    Bytes(Rc<[u8]>),
    Table(u64),
}

impl Scalar {
    pub fn truth(&self) -> bool {
        !matches!(self, Self::Nil | Self::Bool(false))
    }
}

pub fn decode(raw: &Value) -> Option<Scalar> {
    let v = match raw {
        Value::Null => Scalar::Nil,
        Value::Bool(value) => Scalar::Bool(*value),
        Value::Number(value) => number(value.as_f64()?)?,
        Value::Object(fields) => {
            if let Some(id) = fields.get("t") {
                Scalar::Table(id.as_u64()?)
            } else if let Some(hex) = fields.get("s") {
                Scalar::Bytes(hex_bytes(hex.as_str()?)?.into())
            } else {
                Scalar::Number(match fields.get("num")?.as_str()? {
                    "inf" => f64::INFINITY,
                    "-inf" => f64::NEG_INFINITY,
                    "nan" => f64::NAN,
                    "-0" => -0.0,
                    _ => return None,
                })
            }
        }
        _ => return None,
    };
    Some(v)
}

pub fn number(value: f64) -> Option<Scalar> {
    // The reference evaluator retains exact Python integers for integral
    // operands. Hand off any calculation whose integers may round as f64.
    (value.abs() < 9_007_199_254_740_992.0).then_some(Scalar::Number(value))
}

fn hex_bytes(value: &str) -> Option<Vec<u8>> {
    let (pairs, tail) = value.as_bytes().as_chunks::<2>();
    if !tail.is_empty() {
        return None;
    }
    pairs
        .iter()
        .map(|&[hi, lo]| {
            Some((char::from(hi).to_digit(16)? as u8) << 4 | char::from(lo).to_digit(16)? as u8)
        })
        .collect()
}

#[derive(Deserialize)]
pub struct Capture {
    tables: HashMap<String, Table>,
    protos: HashMap<String, Map<String, Value>>,
    #[serde(default)]
    overrides: Vec<Value>,
}

#[derive(Deserialize)]
struct Table {
    arr: Vec<Value>,
    kv: Vec<[Value; 2]>,
    #[serde(default)]
    mt: Value,
    #[serde(default)]
    late: Option<Vec<Value>>,
}

impl Capture {
    pub fn one_prototype(json: &str) -> Option<(Self, String, Rc<[u8]>)> {
        let data: Self = serde_json::from_str(json).ok()?;
        if data.protos.len() != 1 || !data.overrides.is_empty() {
            return None;
        }
        let (key, proto) = data.protos.iter().next()?;
        let Scalar::Bytes(tag) = decode(proto.get("__maker")?)? else {
            return None;
        };
        let key = key.clone();
        Some((data, key, tag))
    }

    pub fn field(&self, proto: &str, name: &str) -> Option<Scalar> {
        decode(self.protos.get(proto)?.get(name)?)
    }

    pub fn at(&self, id: u64, key: &Scalar) -> Option<Scalar> {
        let t = self.tables.get(&id.to_string())?;
        // Lazy slots in a capture must go through the decoder protocol.
        if !matches!(t.mt, Value::Null | Value::Bool(false))
            || t.late.as_ref().is_some_and(|slots| !slots.is_empty())
            || matches!(key, Scalar::Nil)
        {
            return None;
        }
        for [candidate, item] in t.kv.iter().rev() {
            if decode(candidate).as_ref() == Some(key) && !item.is_null() {
                return decode(item);
            }
        }
        if let Scalar::Number(index) = key
            && *index >= 1.0
            && index.fract() == 0.0
            && *index <= t.arr.len() as f64
        {
            return decode(&t.arr[*index as usize - 1]);
        }
        Some(Scalar::Nil)
    }
}
