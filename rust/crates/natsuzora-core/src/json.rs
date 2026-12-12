//! Reading `serde_json` data into the core's `Value`.
//!
//! Not verified, and thin on purpose: it reads the data the way `serde_json`
//! gives it and does not parse or print JSON. The one decision it makes is
//! for a number (spec 3.2): an integer that `serde_json` holds as `i64`
//! stays an `Int`; any other number that is integral and within the safe
//! range (`3.0`) becomes the `Int` it stands for; every other number is a
//! `Float`. Whether an `Int` is in range, and everything else about the
//! data, is checked by the verified `data::check_root`.
//!
//! Trusted: `serde_json` itself, and `Number::as_i64` / `as_f64`.

use crate::types::Value;

const MAX_SAFE: f64 = 9_007_199_254_740_991.0;

/// The core's value for a `serde_json` value.
pub fn from_serde(json: &serde_json::Value) -> Value<'_> {
    match json {
        serde_json::Value::Null => Value::Null,
        serde_json::Value::Bool(b) => Value::Bool(*b),
        serde_json::Value::Number(n) => match n.as_i64() {
            Some(i) => Value::Int(i),
            None => match n.as_f64() {
                Some(f) if f.fract() == 0.0 && (-MAX_SAFE..=MAX_SAFE).contains(&f) => {
                    Value::Int(f as i64)
                }
                _ => Value::Float,
            },
        },
        serde_json::Value::String(s) => Value::Str(s.as_str()),
        serde_json::Value::Array(xs) => Value::Arr(xs.iter().map(from_serde).collect()),
        serde_json::Value::Object(m) => {
            Value::Obj(m.iter().map(|(k, v)| (k.as_str(), from_serde(v))).collect())
        }
    }
}
