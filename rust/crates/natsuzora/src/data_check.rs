//! Saying why data was refused (spec 3.2, 6). The verified core refuses it
//! with the class `Type` and nothing more; this finds the first forbidden
//! value so that the error can name it.

use crate::error::NatsuzoraError;
use serde_json::{Number, Value};

/// Integer range per spec: -9007199254740991 to 9007199254740991 (JavaScript safe integers)
const INTEGER_MIN: i64 = -9_007_199_254_740_991;
const INTEGER_MAX: i64 = 9_007_199_254_740_991;

/// The error for data the core refused: the root is not an object, or a
/// number in it is not an integer in range.
pub(crate) fn why_refused(data: &Value) -> Option<NatsuzoraError> {
    if !data.is_object() {
        return Some(NatsuzoraError::TypeError {
            message: "Root data must be an object".to_string(),
        });
    }
    first_forbidden(data)
}

fn first_forbidden(data: &Value) -> Option<NatsuzoraError> {
    match data {
        Value::Number(n) if integer(n).is_none() => Some(NatsuzoraError::TypeError {
            message: if n.is_i64() || n.is_u64() {
                format!("Integer out of range: {n}")
            } else {
                format!("Floating point numbers are not supported: {n}")
            },
        }),
        Value::Array(items) => items.iter().find_map(first_forbidden),
        Value::Object(fields) => fields.values().find_map(first_forbidden),
        _ => None,
    }
}

/// The integer a number stands for, or None if the number is forbidden.
fn integer(n: &Number) -> Option<i64> {
    let i = match n.as_i64() {
        Some(i) => i,
        None => {
            let f = n.as_f64()?;
            if f.fract() != 0.0 || !(INTEGER_MIN as f64..=INTEGER_MAX as f64).contains(&f) {
                return None;
            }
            f as i64
        }
    };
    (INTEGER_MIN..=INTEGER_MAX).contains(&i).then_some(i)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn test_refused_data() {
        assert!(why_refused(&json!({"a": [1, {"b": "x"}]})).is_none());
        assert!(why_refused(&json!([])).is_some());
        assert!(why_refused(&json!({"a": 1.5})).is_some());
        assert!(why_refused(&json!({"a": [9007199254740992i64]})).is_some());
        let big = why_refused(&json!({"a": u64::MAX})).unwrap().to_string();
        assert!(big.contains("Integer out of range"), "{big}");
        assert!(why_refused(&json!({"a": 3.0})).is_none());
    }
}
