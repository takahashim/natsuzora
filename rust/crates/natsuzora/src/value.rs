//! Reading the input data (spec 3): the data is a `serde_json::Value`,
//! borrowed for the whole render and never converted.
//!
//! A number is an integer if it is integral and within ±(2⁵³−1); `3.0` is
//! the integer 3. Any other number is forbidden (spec 3.2). `check_data`
//! rejects forbidden values before evaluation, so the helpers that read a
//! value during evaluation may assume every number is an integer.

use crate::ast::Modifier;
use crate::error::{NatsuzoraError, Result};
use serde_json::{Number, Value};

/// Integer range per spec: -9007199254740991 to 9007199254740991 (JavaScript safe integers)
pub const INTEGER_MIN: i64 = -9_007_199_254_740_991;
pub const INTEGER_MAX: i64 = 9_007_199_254_740_991;

/// The text of a value, as `text` gives it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Text<'a> {
    Str(&'a str),
    Integer(i64),
}

/// Fails on the first forbidden value in the data (spec 3.2): a number
/// that is not an integer in range. Checked before evaluation (spec 6).
pub fn check_data(data: &Value) -> Result<()> {
    match data {
        Value::Number(n) if integer(n).is_none() => Err(NatsuzoraError::TypeError {
            message: match n.as_i64() {
                Some(i) => format!("Integer out of range: {i}"),
                None => format!("Floating point numbers are not supported: {n}"),
            },
        }),
        Value::Array(items) => items.iter().try_for_each(check_data),
        Value::Object(fields) => fields.values().try_for_each(check_data),
        _ => Ok(()),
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

/// Truthiness (spec 3.3). Falsy values: false, null, 0, "", [], {}
pub fn is_truthy(value: &Value) -> bool {
    match value {
        Value::Null => false,
        Value::Bool(b) => *b,
        Value::Number(n) => integer(n) != Some(0),
        Value::String(s) => !s.is_empty(),
        Value::Array(items) => !items.is_empty(),
        Value::Object(fields) => !fields.is_empty(),
    }
}

/// The text a variable tag writes (spec 3.4, 4.4): only a string or an
/// integer has one. With `?`, null writes nothing; with `!`, null and the
/// empty string are errors.
pub fn text(value: &Value, modifier: Modifier) -> Result<Text<'_>> {
    let error = |message: &str| {
        Err(NatsuzoraError::TypeError {
            message: message.to_string(),
        })
    };
    match (value, modifier) {
        (Value::Null, Modifier::Nullable) => Ok(Text::Str("")),
        (Value::Null, Modifier::Required) => error("Cannot stringify null value with '!' modifier"),
        (Value::String(s), Modifier::Required) if s.is_empty() => {
            error("Cannot stringify empty string with '!' modifier")
        }
        (Value::String(s), _) => Ok(Text::Str(s)),
        (Value::Number(n), _) => match integer(n) {
            Some(i) => Ok(Text::Integer(i)),
            None => error("Cannot stringify a number that is not an integer"),
        },
        (Value::Null, Modifier::None) => error("Cannot stringify null value without '?' modifier"),
        (Value::Bool(_), _) => error("Cannot stringify boolean value"),
        (Value::Array(_), _) => error("Cannot stringify array"),
        (Value::Object(_), _) => error("Cannot stringify object"),
    }
}

/// The type name for error messages (Ruby's class names, as the Ruby
/// implementation reports them).
pub fn type_name(value: &Value) -> &'static str {
    match value {
        Value::Null => "NilClass",
        Value::Bool(true) => "TrueClass",
        Value::Bool(false) => "FalseClass",
        Value::Number(_) => "Integer",
        Value::String(_) => "String",
        Value::Array(_) => "Array",
        Value::Object(_) => "Hash",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn test_truthy() {
        for falsy in [json!(false), json!(null), json!(0), json!(0.0), json!(-0.0)] {
            assert!(!is_truthy(&falsy), "{falsy}");
        }
        for falsy in [json!(""), json!([]), json!({})] {
            assert!(!is_truthy(&falsy), "{falsy}");
        }
        for truthy in [
            json!(true),
            json!(1),
            json!(-1),
            json!(2.0),
            json!("a"),
            json!([0]),
            json!({"a": 0}),
        ] {
            assert!(is_truthy(&truthy), "{truthy}");
        }
    }

    #[test]
    fn test_text() {
        let text = |v: Value, m: Modifier| super::text(&v, m).map(|t| format!("{t:?}")).ok();

        assert_eq!(
            text(json!("hello"), Modifier::None).as_deref(),
            Some("Str(\"hello\")")
        );
        assert_eq!(
            text(json!(-42), Modifier::None).as_deref(),
            Some("Integer(-42)")
        );
        assert_eq!(
            text(json!(3.0), Modifier::None).as_deref(),
            Some("Integer(3)")
        );
        assert_eq!(
            text(json!(null), Modifier::Nullable).as_deref(),
            Some("Str(\"\")")
        );
        assert_eq!(
            text(json!(""), Modifier::None).as_deref(),
            Some("Str(\"\")")
        );

        assert_eq!(text(json!(null), Modifier::None), None);
        assert_eq!(text(json!(null), Modifier::Required), None);
        assert_eq!(text(json!(""), Modifier::Required), None);
        assert_eq!(text(json!(true), Modifier::Nullable), None);
        assert_eq!(text(json!([]), Modifier::None), None);
        assert_eq!(text(json!({}), Modifier::None), None);
    }

    #[test]
    fn test_check_data() {
        assert!(check_data(&json!({"a": [1, 2.0, -9007199254740991_i64, {"b": "x"}]})).is_ok());
        assert!(check_data(&json!(9007199254740991.0)).is_ok());

        for forbidden in [
            json!({"a": [1.5]}),
            json!(9007199254740992_i64),
            json!(-9007199254740992_i64),
            json!(9007199254740992.0),
            json!(u64::MAX),
        ] {
            assert!(
                matches!(
                    check_data(&forbidden),
                    Err(NatsuzoraError::TypeError { .. })
                ),
                "{forbidden}"
            );
        }
    }
}
