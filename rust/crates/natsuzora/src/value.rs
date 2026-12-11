//! Runtime value types for Natsuzora templates.

use crate::ast::Modifier;
use crate::error::{NatsuzoraError, Result};
use serde_json::Value as JsonValue;
use std::collections::HashMap;

/// Integer range per spec: -9007199254740991 to 9007199254740991 (JavaScript safe integers)
pub const INTEGER_MIN: i64 = -9_007_199_254_740_991;
pub const INTEGER_MAX: i64 = 9_007_199_254_740_991;

/// The text of a value, as `Value::text` gives it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Text<'a> {
    Str(&'a str),
    Integer(i64),
}

/// Runtime value type for Natsuzora templates
#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    Integer(i64),
    String(String),
    Array(Vec<Value>),
    Object(HashMap<String, Value>),
}

impl Value {
    /// Convert a JSON value to a Natsuzora Value
    pub fn from_json(json: JsonValue) -> Result<Self> {
        match json {
            JsonValue::Null => Ok(Value::Null),
            JsonValue::Bool(b) => Ok(Value::Bool(b)),
            JsonValue::Number(n) => {
                if let Some(i) = n.as_i64() {
                    if (INTEGER_MIN..=INTEGER_MAX).contains(&i) {
                        Ok(Value::Integer(i))
                    } else {
                        Err(NatsuzoraError::TypeError {
                            message: format!("Integer out of range: {i}"),
                        })
                    }
                } else if let Some(f) = n.as_f64() {
                    if f.fract() == 0.0 && (INTEGER_MIN as f64..=INTEGER_MAX as f64).contains(&f) {
                        Ok(Value::Integer(f as i64))
                    } else {
                        Err(NatsuzoraError::TypeError {
                            message: format!("Floating point numbers are not supported: {f}"),
                        })
                    }
                } else {
                    Err(NatsuzoraError::TypeError {
                        message: "Invalid number".to_string(),
                    })
                }
            }
            JsonValue::String(s) => Ok(Value::String(s)),
            JsonValue::Array(arr) => {
                let values: Result<Vec<Value>> = arr.into_iter().map(Value::from_json).collect();
                Ok(Value::Array(values?))
            }
            JsonValue::Object(obj) => {
                let values: Result<HashMap<_, _>> = obj
                    .into_iter()
                    .map(|(k, v)| Ok((k, Value::from_json(v)?)))
                    .collect();
                Ok(Value::Object(values?))
            }
        }
    }

    /// Check if the value is truthy per spec section 3.3
    /// Falsy values: false, null, 0, "", [], {}
    pub fn is_truthy(&self) -> bool {
        match self {
            Value::Null => false,
            Value::Bool(b) => *b,
            Value::Integer(n) => *n != 0,
            Value::String(s) => !s.is_empty(),
            Value::Array(arr) => !arr.is_empty(),
            Value::Object(obj) => !obj.is_empty(),
        }
    }

    /// The text a variable tag writes (spec 3.4, 4.4): only a string or an
    /// integer has one. With `?`, null writes nothing; with `!`, null and the
    /// empty string are errors.
    pub fn text(&self, modifier: Modifier) -> Result<Text<'_>> {
        let error = |message: &str| {
            Err(NatsuzoraError::TypeError {
                message: message.to_string(),
            })
        };
        match (self, modifier) {
            (Value::Null, Modifier::Nullable) => Ok(Text::Str("")),
            (Value::Null, Modifier::Required) => {
                error("Cannot stringify null value with '!' modifier")
            }
            (Value::String(s), Modifier::Required) if s.is_empty() => {
                error("Cannot stringify empty string with '!' modifier")
            }
            (Value::String(s), _) => Ok(Text::Str(s)),
            (Value::Integer(n), _) => Ok(Text::Integer(*n)),
            (Value::Null, Modifier::None) => {
                error("Cannot stringify null value without '?' modifier")
            }
            (Value::Bool(_), _) => error("Cannot stringify boolean value"),
            (Value::Array(_), _) => error("Cannot stringify array"),
            (Value::Object(_), _) => error("Cannot stringify object"),
        }
    }

    /// Get the type name for error messages (uses Ruby class names)
    pub fn type_name(&self) -> &'static str {
        match self {
            Value::Null => "NilClass",
            Value::Bool(true) => "TrueClass",
            Value::Bool(false) => "FalseClass",
            Value::Integer(_) => "Integer",
            Value::String(_) => "String",
            Value::Array(_) => "Array",
            Value::Object(_) => "Hash",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn test_truthy() {
        assert!(!Value::Null.is_truthy());
        assert!(!Value::Bool(false).is_truthy());
        assert!(Value::Bool(true).is_truthy());
        assert!(!Value::Integer(0).is_truthy());
        assert!(Value::Integer(1).is_truthy());
        assert!(Value::Integer(-1).is_truthy());
        assert!(!Value::String("".to_string()).is_truthy());
        assert!(Value::String("hello".to_string()).is_truthy());
        assert!(!Value::Array(vec![]).is_truthy());
        assert!(Value::Array(vec![Value::Integer(1)]).is_truthy());
        assert!(!Value::Object(HashMap::new()).is_truthy());
    }

    #[test]
    fn test_text() {
        let text = |v: Value, m: Modifier| v.text(m).map(|t| format!("{t:?}")).ok();
        let s = |v: &str| Value::String(v.to_string());

        assert_eq!(
            text(s("hello"), Modifier::None).as_deref(),
            Some("Str(\"hello\")")
        );
        assert_eq!(
            text(Value::Integer(-42), Modifier::None).as_deref(),
            Some("Integer(-42)")
        );
        assert_eq!(
            text(Value::Null, Modifier::Nullable).as_deref(),
            Some("Str(\"\")")
        );
        assert_eq!(text(s(""), Modifier::None).as_deref(), Some("Str(\"\")"));

        assert_eq!(text(Value::Null, Modifier::None), None);
        assert_eq!(text(Value::Null, Modifier::Required), None);
        assert_eq!(text(s(""), Modifier::Required), None);
        assert_eq!(text(Value::Bool(true), Modifier::Nullable), None);
        assert_eq!(text(Value::Array(vec![]), Modifier::None), None);
        assert_eq!(text(Value::Object(HashMap::new()), Modifier::None), None);
    }

    #[test]
    fn test_from_json() {
        let value = Value::from_json(json!({"name": "test", "count": 42})).unwrap();
        if let Value::Object(obj) = value {
            assert_eq!(obj.get("name"), Some(&Value::String("test".to_string())));
            assert_eq!(obj.get("count"), Some(&Value::Integer(42)));
        } else {
            panic!("Expected Object");
        }
    }
}
