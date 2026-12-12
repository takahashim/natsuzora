//! Proofs about the specification that no executable code depends on: what
//! the Lean development proves of its reference (`VERIFICATION.md` lists
//! which theorem is which). Each module is a statement about the
//! specification functions of the other modules; a plain `cargo build`
//! has nothing to compile here.

pub mod lexrel;
pub mod literal;
pub mod props;
pub mod prov;
pub mod trimrel;
pub mod xss;
