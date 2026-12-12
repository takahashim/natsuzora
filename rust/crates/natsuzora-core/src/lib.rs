//! The verified core of the Natsuzora renderer.
//!
//! Everything here is Rust code that is also checked by Verus
//! (`cargo verus verify -p natsuzora-core`): the executable functions
//! are proved to compute what the specification functions state, and
//! the specification (`spec` in each module) is a port of the Lean
//! reference in `formal/Natsuzora/Spec/`. A plain `cargo build` erases
//! the proof annotations.

pub mod types;
pub mod args;
pub mod text;
pub mod eval;
pub mod data;
pub mod xss;
pub mod audit;
pub mod props;
pub mod prov;
pub mod literal;
#[cfg(feature = "serde_json")]
pub mod json;
pub mod lex;
pub mod lexrel;
pub mod trim;
pub mod trimrel;
pub mod tag;
pub mod block;
pub mod parse;
pub mod partials;
pub mod api;
