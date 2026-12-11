//! Name resolution during rendering: the root data and the local bindings
//! of `each` and `include`, borrowed from the data for the whole render.

use crate::error::{Location, NatsuzoraError, Result};
use crate::value::Value;
use std::collections::HashMap;

/// The names visible at a point of the template. Bindings are pushed and
/// popped in a stack; a name is looked up from the innermost binding out,
/// then in the root data.
pub struct Context<'d> {
    root: &'d HashMap<String, Value>,
    locals: Vec<(String, &'d Value)>,
}

impl<'d> Context<'d> {
    /// The root data must be an object (spec 3.2).
    pub fn new(root: &'d Value) -> Result<Self> {
        match root {
            Value::Object(root) => Ok(Self {
                root,
                locals: Vec::new(),
            }),
            _ => Err(NatsuzoraError::TypeError {
                message: "Root data must be an object".to_string(),
            }),
        }
    }

    /// Resolve a path (e.g., ["user", "profile", "name"]).
    pub fn resolve(&self, path: &[String], location: Location) -> Result<&'d Value> {
        let (name, rest) = path
            .split_first()
            .ok_or_else(|| NatsuzoraError::UndefinedVariable {
                message: "Undefined variable: <empty path>".to_string(),
                location,
            })?;

        let mut value = self.resolve_name(name, location)?;
        for segment in rest {
            value = access_property(value, segment, location)?;
        }
        Ok(value)
    }

    /// Fails if `name` is already bound, in the root data or by an outer
    /// binding: an `each` variable must not shadow (spec 5.2). Include
    /// arguments are not checked.
    pub fn check_shadowing(&self, name: &str) -> Result<()> {
        let origin = if self.root.contains_key(name) {
            "root data"
        } else if self.locals.iter().any(|(n, _)| n == name) {
            "outer local scope"
        } else {
            return Ok(());
        };
        Err(NatsuzoraError::ShadowingError {
            name: name.to_string(),
            origin: origin.to_string(),
        })
    }

    /// Bind `name` to `value`, innermost.
    pub fn push(&mut self, name: &str, value: &'d Value) {
        self.locals.push((name.to_string(), value));
    }

    /// Rebind the innermost binding, for the next element of an `each`.
    pub fn rebind_innermost(&mut self, value: &'d Value) {
        if let Some((_, slot)) = self.locals.last_mut() {
            *slot = value;
        }
    }

    /// Remove the innermost `count` bindings.
    pub fn pop(&mut self, count: usize) {
        self.locals
            .truncate(self.locals.len().saturating_sub(count));
    }

    fn resolve_name(&self, name: &str, location: Location) -> Result<&'d Value> {
        self.locals
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|&(_, value)| value)
            .or_else(|| self.root.get(name))
            .ok_or_else(|| NatsuzoraError::UndefinedVariable {
                message: format!("Undefined variable: {name}"),
                location,
            })
    }
}

/// Access a property on an object value.
fn access_property<'d>(value: &'d Value, key: &str, location: Location) -> Result<&'d Value> {
    match value {
        Value::Object(obj) => obj
            .get(key)
            .ok_or_else(|| NatsuzoraError::UndefinedVariable {
                message: format!("Undefined property: {key}"),
                location,
            }),
        _ => Err(NatsuzoraError::TypeError {
            message: format!("Cannot access property '{key}' on non-object"),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn loc() -> Location {
        Location::new(1, 1, 0)
    }

    fn path(names: &[&str]) -> Vec<String> {
        names.iter().map(|n| n.to_string()).collect()
    }

    fn root() -> Value {
        let user = HashMap::from([(
            "email".to_string(),
            Value::String("alice@example.com".to_string()),
        )]);
        Value::Object(HashMap::from([
            ("name".to_string(), Value::String("Alice".to_string())),
            ("user".to_string(), Value::Object(user)),
        ]))
    }

    #[test]
    fn test_resolve_simple() {
        let data = root();
        let ctx = Context::new(&data).unwrap();
        let value = ctx.resolve(&path(&["name"]), loc()).unwrap();
        assert_eq!(value, &Value::String("Alice".to_string()));
    }

    #[test]
    fn test_resolve_path() {
        let data = root();
        let ctx = Context::new(&data).unwrap();
        let value = ctx.resolve(&path(&["user", "email"]), loc()).unwrap();
        assert_eq!(value, &Value::String("alice@example.com".to_string()));
    }

    #[test]
    fn test_undefined_variable() {
        let data = root();
        let ctx = Context::new(&data).unwrap();
        assert!(ctx.resolve(&path(&["unknown"]), loc()).is_err());
    }

    #[test]
    fn test_root_must_be_object() {
        let data = Value::Array(vec![]);
        assert!(matches!(
            Context::new(&data),
            Err(NatsuzoraError::TypeError { .. })
        ));
    }

    #[test]
    fn test_bindings() {
        let data = root();
        let (one, two) = (Value::Integer(1), Value::Integer(2));
        let mut ctx = Context::new(&data).unwrap();

        ctx.push("item", &one);
        assert_eq!(ctx.resolve(&path(&["item"]), loc()).unwrap(), &one);
        ctx.rebind_innermost(&two);
        assert_eq!(ctx.resolve(&path(&["item"]), loc()).unwrap(), &two);

        ctx.pop(1);
        assert!(ctx.resolve(&path(&["item"]), loc()).is_err());
    }

    #[test]
    fn test_shadowing() {
        let data = root();
        let one = Value::Integer(1);
        let mut ctx = Context::new(&data).unwrap();

        assert!(matches!(
            ctx.check_shadowing("name"),
            Err(NatsuzoraError::ShadowingError { .. })
        ));
        assert!(ctx.check_shadowing("item").is_ok());
        ctx.push("item", &one);
        assert!(matches!(
            ctx.check_shadowing("item"),
            Err(NatsuzoraError::ShadowingError { .. })
        ));
    }

    #[test]
    fn test_binding_hides_root() {
        // Include arguments are bound without the shadowing check.
        let data = root();
        let bob = Value::String("Bob".to_string());
        let mut ctx = Context::new(&data).unwrap();
        ctx.push("name", &bob);
        assert_eq!(ctx.resolve(&path(&["name"]), loc()).unwrap(), &bob);
    }
}
