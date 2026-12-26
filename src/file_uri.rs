//! Local file URIs are the only bridge from LSP documents to the disk.
//! Work with lexical paths, so a symlinked source uses the same sibling
//! directory as the CLI and an open overlay keeps its own file identity.
use crate::lf_parse::ident;
use std::cell::OnceCell;
use std::fmt::Write;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::rc::Rc;

pub(crate) fn path(uri: &str) -> Option<PathBuf> {
    let (scheme, rest) = uri.split_once("://")?;
    let (host, raw) = rest.split_once('/')?;
    if !scheme.eq_ignore_ascii_case("file")
        || (!host.is_empty() && !host.eq_ignore_ascii_case("localhost"))
    {
        return None;
    }
    let mut bytes = Vec::with_capacity(raw.len() + 1);
    #[cfg(not(windows))]
    bytes.push(b'/');
    let mut input = raw.bytes();
    while let Some(b) = input.next() {
        let b = match b {
            b'%' => {
                let mut hex = || (input.next()? as char).to_digit(16);
                let c = (hex()? * 16 + hex()?) as u8;
                if matches!(c, 0 | b'/' | b'\\') {
                    return None;
                }
                c
            }
            b if b.is_ascii_alphanumeric() || b"/-._~!$&'()*+,;=:@".contains(&b) => b,
            _ => return None,
        };
        bytes.push(b);
    }
    let decoded = String::from_utf8(bytes).ok()?;
    let parts = decoded.strip_prefix('/').unwrap_or(&decoded);
    if parts.split('/').any(|s| matches!(s, "" | "." | "..")) {
        return None;
    }
    #[cfg(windows)]
    if !decoded.as_bytes().first()?.is_ascii_alphabetic()
        || !decoded.get(1..)?.starts_with(":/")
        || decoded.get(3..)?.contains(':')
    {
        return None;
    }
    let path = PathBuf::from(decoded);
    path.is_absolute().then_some(path)
}

pub(crate) fn name(path: &Path) -> Option<String> {
    if !path.is_absolute() {
        return None;
    }
    let mut uri = String::from("file://");
    #[cfg(windows)]
    uri.push('/');
    for b in path.to_str()?.bytes() {
        if b == b'/' || b == std::path::MAIN_SEPARATOR as u8 {
            uri.push('/');
        } else if b.is_ascii_alphanumeric() || b"-._~".contains(&b) {
            uri.push(b as char);
        } else {
            write!(uri, "%{b:02X}").unwrap();
        }
    }
    Some(uri)
}

pub(crate) fn normalize(uri: &str) -> String {
    path(uri)
        .and_then(|p| name(&p))
        .unwrap_or_else(|| uri.to_owned())
}

fn module_file(module: &str, suffix: &str) -> bool {
    matches!(suffix, "no" | "lno")
        && ident(module)
        && module
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\''))
}

pub(crate) fn sibling(uri: &str, module: &str, suffix: &str) -> Option<String> {
    if !module_file(module, suffix) {
        return None;
    }
    name(&path(uri)?.with_file_name(format!("{module}.{suffix}")))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Stamp {
    len: u64,
    #[cfg(unix)]
    id: (u64, u64, i64, i64, i64, i64),
    #[cfg(not(unix))]
    modified: Option<std::time::SystemTime>,
}

fn inspect(uri: &str) -> Result<Option<(PathBuf, fs::Metadata)>, String> {
    let Some(path) = path(uri) else {
        return Ok(None);
    };
    let Some((module, suffix)) = path
        .file_name()
        .and_then(|n| n.to_str())
        .and_then(|s| s.rsplit_once('.'))
    else {
        return Ok(None);
    };
    if !module_file(module, suffix) {
        return Ok(None);
    }
    match fs::metadata(&path) {
        Ok(m) if m.is_file() => Ok(Some((path, m))),
        Ok(_) => Err(format!("cannot read {uri}: not a regular file")),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("cannot inspect {uri}: {e}")),
    }
}

pub(crate) fn stamp(uri: &str) -> Result<Option<Stamp>, String> {
    #[cfg(unix)]
    use std::os::unix::fs::MetadataExt;
    Ok(inspect(uri)?.map(|(_, m)| Stamp {
        len: m.len(),
        #[cfg(unix)]
        id: (
            m.dev(),
            m.ino(),
            m.mtime(),
            m.mtime_nsec(),
            m.ctime(),
            m.ctime_nsec(),
        ),
        #[cfg(not(unix))]
        modified: m.modified().ok(),
    }))
}

// One read, including failures, per selected sibling in a snapshot.
#[derive(Clone, Default)]
pub(crate) struct Body(Rc<OnceCell<Result<Rc<str>, String>>>);

impl Body {
    pub(crate) fn read(&self, uri: &str) -> Result<Rc<str>, String> {
        self.0
            .get_or_init(|| {
                read(uri)?
                    .map(Rc::from)
                    .ok_or_else(|| format!("cannot read {uri}: file disappeared"))
            })
            .clone()
    }

    pub(crate) fn loaded(&self) -> Option<&Result<Rc<str>, String>> {
        self.0.get()
    }
}

pub(crate) fn read(uri: &str) -> Result<Option<String>, String> {
    let Some((path, _)) = inspect(uri)? else {
        return Ok(None);
    };
    let error = |e| format!("cannot read {uri}: {e}");
    let mut options = fs::File::options();
    options.read(true);
    // On these Linux ABIs, O_NONBLOCK also prevents a swapped-in FIFO
    // from waiting for a writer between inspection and open.
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))]
    std::os::unix::fs::OpenOptionsExt::custom_flags(&mut options, 0o4000);
    let mut file = options.open(path).map_err(error)?;
    if !file.metadata().map_err(error)?.is_file() {
        return Err(format!("cannot read {uri}: not a regular file"));
    }
    let mut body = String::new();
    file.read_to_string(&mut body).map_err(error)?;
    Ok(Some(body))
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn local_uri_roundtrip_and_siblings() {
        let root = "file://localhost/work/%ce%bb%20%23%25%3f/%63lient.no";
        let here = Path::new("/work/λ #%?/client.no");
        let key = "file:///work/%CE%BB%20%23%25%3F/client.no";
        assert_eq!(path(root).as_deref(), Some(here));
        assert_eq!(name(here).as_deref(), Some(key));
        assert_eq!(normalize(root), key);
        assert_eq!(
            sibling(root, "q'", "lno").unwrap(),
            "file:///work/%CE%BB%20%23%25%3F/q%27.lno"
        );
        for module in ["../x", "other/x", "a::x", "a.b", "a%2fb", "type"] {
            assert!(sibling(root, module, "no").is_none());
        }
        assert!(sibling(root, "lib", "txt").is_none());
    }

    #[test]
    fn virtual_or_malformed_names_never_select_disk_files() {
        for uri in [
            "main.no",
            "untitled:main.no",
            "file:relative.no",
            "ssh://localhost/path/x.no",
            "file://server/share/x.no",
            "file:////server/share/x.no",
            "file:///a%2fb/x.no",
            "file:///a%5Cb/x.no",
            "file:///%00/x.no",
            "file:///%ff/x.no",
            "file:///a/%2e%2e/x.no",
            "file:///a%g0/x.no",
            "file:///x.no?rev=3",
            "file:///x.no#v",
            "file:///a/x.no%",
        ] {
            assert_eq!(normalize(uri), uri);
            assert!(path(uri).is_none(), "{uri}");
            assert!(read(uri).unwrap().is_none());
            assert!(stamp(uri).unwrap().is_none());
        }
    }
}
