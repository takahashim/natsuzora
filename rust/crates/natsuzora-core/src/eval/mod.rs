//! Evaluation: the specification (`spec`), how the renderer's state reads
//! as specification values (`view`), and the renderer, proved equal to the
//! specification (`exec`).

mod exec;
mod spec;
mod view;

pub use exec::*;
pub use spec::*;
#[cfg(verus_only)]
pub use view::*;
