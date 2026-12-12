//! Where partials come from: the include root, the names that may be
//! asked for, and reading a partial's file without leaving the root.

use crate::error::{NatsuzoraError, Result};
use std::fs;
use std::path::{Path, PathBuf};

pub(super) struct IncludePathResolver {
    include_root: PathBuf,
}

impl IncludePathResolver {
    pub(super) fn new(include_root: impl AsRef<Path>) -> Result<Self> {
        let include_root =
            include_root
                .as_ref()
                .canonicalize()
                .map_err(|e| NatsuzoraError::IncludeError {
                    message: format!("Invalid include root: {e}"),
                })?;
        Ok(Self { include_root })
    }

    pub(super) fn resolve_template_path(&self, name: &str) -> PathBuf {
        let mut segments: Vec<String> = name
            .split('/')
            .filter(|segment| !segment.is_empty())
            .map(|segment| segment.to_string())
            .collect();

        if let Some(last) = segments.last_mut() {
            *last = format!("_{last}");
        }

        let mut path = self.include_root.clone();
        for segment in &segments {
            path.push(segment);
        }
        path.set_extension("ntzr");
        path
    }

    pub(super) fn ensure_within_root(&self, path: &Path) -> Result<()> {
        let candidate = self.canonicalize_candidate(path)?;
        if self.within_root(&candidate) {
            return Ok(());
        }

        Err(NatsuzoraError::IncludeError {
            message: format!("Path traversal detected: {}", path.display()),
        })
    }

    fn canonicalize_candidate(&self, path: &Path) -> Result<PathBuf> {
        if path.exists() {
            return path
                .canonicalize()
                .map_err(|e| NatsuzoraError::IncludeError {
                    message: format!("Failed to resolve include path: {e}"),
                });
        }

        let (existing_parent, missing_segments) = split_existing_parent(path);
        let mut resolved =
            existing_parent
                .canonicalize()
                .map_err(|e| NatsuzoraError::IncludeError {
                    message: format!("Failed to resolve include path: {e}"),
                })?;
        for segment in missing_segments {
            resolved.push(segment);
        }
        Ok(resolved)
    }

    fn within_root(&self, path: &Path) -> bool {
        path == self.include_root || path.starts_with(&self.include_root)
    }
}

fn split_existing_parent(path: &Path) -> (PathBuf, Vec<String>) {
    let mut cursor = path.to_path_buf();
    let mut missing_segments = Vec::new();

    while !cursor.exists() {
        let Some(name) = cursor.file_name().and_then(|s| s.to_str()) else {
            break;
        };
        missing_segments.push(name.to_string());

        let Some(parent) = cursor.parent() else {
            break;
        };

        if parent == cursor {
            break;
        }
        cursor = parent.to_path_buf();
    }

    missing_segments.reverse();
    (cursor, missing_segments)
}

/// Validate include name at runtime
pub(super) fn validate_include_name(name: &str) -> Result<()> {
    if !name.starts_with('/') {
        return Err(NatsuzoraError::IncludeError {
            message: format!("Include name must start with '/': {name}"),
        });
    }

    if name.contains("..") || name.contains("//") || name.contains('\\') || name.contains(':') {
        return Err(NatsuzoraError::IncludeError {
            message: format!("Invalid include name (path traversal): {name}"),
        });
    }

    for segment in name.split('/').filter(|s| !s.is_empty()) {
        if !is_valid_segment(segment) {
            return Err(NatsuzoraError::IncludeError {
                message: format!("Invalid include segment '{segment}' in '{name}'"),
            });
        }
    }

    Ok(())
}

fn is_valid_segment(segment: &str) -> bool {
    let mut chars = segment.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}


/// The partials' files under an include root. Every read goes through
/// `read`: the name is checked, the path is kept inside the root, and only
/// then is the file opened.
pub(super) struct PartialSource {
    resolver: IncludePathResolver,
}

impl PartialSource {
    pub(super) fn new(include_root: impl AsRef<Path>) -> Result<Self> {
        Ok(Self {
            resolver: IncludePathResolver::new(include_root)?,
        })
    }

    pub(super) fn path(&self, name: &str) -> PathBuf {
        self.resolver.resolve_template_path(name)
    }

    /// `name (path)`, for the trace of an error in that partial.
    pub(super) fn describe(&self, name: &str) -> String {
        format!("{name} ({})", self.path(name).display())
    }

    /// The bytes of the partial `name`. The errors are the include errors of
    /// spec 6: an invalid name, a path that leaves the root, a file that is
    /// not there, one that cannot be read.
    pub(super) fn read(&self, name: &str) -> Result<Vec<u8>> {
        validate_include_name(name)?;
        let path = self.path(name);
        self.resolver.ensure_within_root(&path)?;
        if !path.is_file() {
            return Err(NatsuzoraError::IncludeError {
                message: format!("Include file not found: {} ({})", name, path.display()),
            });
        }
        Ok(fs::read(&path)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_validate_name_valid() {
        assert!(validate_include_name("/components/card").is_ok());
        assert!(validate_include_name("/a/b/c").is_ok());
        assert!(validate_include_name("/shared/layout/header").is_ok());
    }

    #[test]
    fn test_validate_name_invalid() {
        assert!(validate_include_name("no-slash").is_err());
        assert!(validate_include_name("/with/../traversal").is_err());
        assert!(validate_include_name("/with//double").is_err());
        assert!(validate_include_name("/with-dash").is_err());
    }

}
