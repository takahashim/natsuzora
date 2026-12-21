//! Evaluation: the specification (`spec`), how the renderer's state reads
//! as specification values (`view`), and the renderer, proved equal to the
//! specification (`exec`).

mod exec;
mod failure;
mod spec;
mod view;

pub use exec::*;
pub use failure::*;
pub use spec::*;
pub use view::*;
