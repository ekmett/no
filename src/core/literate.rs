//! Literate source, before tokenization and layout. Blank prose byte
//! for byte so every token points into the original editor buffer.
use std::borrow::Cow;
use std::ops::Range;
use std::path::Path;

/// Match raw names and document URIs. Only URI paths have queries
/// and fragments. Use the path entry points for filesystem names.
pub fn is_literate(name: &str) -> bool {
    let Some((scheme, rest)) = name.split_once(':') else {
        return name.ends_with(".lno");
    };
    if !scheme.starts_with(|c: char| c.is_ascii_alphabetic())
        || !scheme
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.'))
    {
        return name.ends_with(".lno");
    }
    let path = rest.split(['?', '#']).next().unwrap_or_default();
    // A URI with authority and no path doesn't name a literate document.
    let path = match path.strip_prefix("//") {
        Some(authority) => authority.split_once('/').map_or("", |(_, p)| p),
        None => path,
    };
    path.ends_with(".lno")
}

#[derive(Clone, Copy, PartialEq)]
enum Line {
    Blank,
    Prose,
    Bird,
}

fn walk(source: &str, mut visit: impl FnMut(Range<usize>)) -> Result<(), String> {
    let mut block = None;
    let mut previous = Line::Blank;
    let mut start = 0;
    for (i, raw) in source.split('\n').enumerate() {
        let number = i + 1;
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        let end = start + line.len();
        let kind = if line.starts_with("\\begin{code}") {
            if block.replace(number).is_some() {
                return Err(format!("line {number}: nested \\begin{{code}}"));
            }
            Line::Blank
        } else if line.starts_with("\\end{code}") {
            if block.take().is_none() {
                return Err(format!("line {number}: unmatched \\end{{code}}"));
            }
            Line::Blank
        } else if block.is_some() {
            visit(start..end);
            Line::Blank
        } else if line.starts_with('>') {
            visit(start + 1..end);
            Line::Bird
        } else if line.trim().is_empty() {
            Line::Blank
        } else {
            Line::Prose
        };
        if matches!(
            (previous, kind),
            (Line::Bird, Line::Prose) | (Line::Prose, Line::Bird)
        ) {
            return Err(format!(
                "line {number}: expected a blank line between prose and a '>' code line"
            ));
        }
        previous = kind;
        start += raw.len() + 1;
    }
    if let Some(n) = block {
        return Err(format!("line {n}: unclosed \\begin{{code}}"));
    }
    Ok(())
}

fn mask(source: &str, mut visit: impl FnMut(Range<usize>)) -> Result<String, String> {
    let mut bytes = source.as_bytes().to_vec();
    let mut start = 0;
    let mut blank = |range: Range<usize>| {
        for b in &mut bytes[range] {
            if !matches!(*b, b'\r' | b'\n') {
                *b = b' ';
            }
        }
    };
    walk(source, |range| {
        blank(start..range.start);
        start = range.end;
        visit(range);
    })?;
    blank(start..source.len());
    Ok(String::from_utf8(bytes).expect("complete UTF-8 ranges"))
}

/// A filesystem path may contain non-UTF-8 bytes or literal '#' and '?'.
pub fn is_literate_path(path: &Path) -> bool {
    path.as_os_str().as_encoded_bytes().ends_with(b".lno")
}

pub fn prepare_path(path: &Path, source: String) -> Result<String, String> {
    prepare_if(is_literate_path(path), source)
}

/// Prepare an owned editor document or imported module.
pub fn prepare(name: &str, source: String) -> Result<String, String> {
    prepare_if(is_literate(name), source)
}

fn prepare_if(enabled: bool, source: String) -> Result<String, String> {
    if enabled {
        mask(&source, |_| {})
    } else {
        Ok(source)
    }
}

/// Half-open code ranges exclude the marker and line terminators.
/// The end offset, even on an empty code line, allows insertion.
pub fn unlit_with_ranges<'a>(
    name: &str,
    source: &'a str,
) -> Result<(Cow<'a, str>, Vec<Range<usize>>), String> {
    let mut ranges = Vec::new();
    let text = if is_literate(name) {
        Cow::Owned(mask(source, |r| ranges.push(r))?)
    } else {
        let mut start = 0;
        for line in source.split('\n') {
            ranges.push(start..start + line.strip_suffix('\r').unwrap_or(line).len());
            start += line.len() + 1;
        }
        Cow::Borrowed(source)
    };
    Ok((text, ranges))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{lf::Kernel, lf_parse::Parser};

    fn load(text: &str) -> Result<Parser, String> {
        let mut doc = Parser::new(&prepare("lesson.lno", text.into())?)?;
        doc.run(&mut Kernel::new(100_000), false)?;
        Ok(doc)
    }

    #[test]
    fn suffix_selects_literate_mode() -> Result<(), String> {
        let raw = ">payload\ntext";
        for name in [
            "lesson.no",
            "module.lno.no",
            "draft.LNO",
            "file:///demo.no?q=x.lno",
            "file://host.lno",
            "untitled:lesson.no#copy.lno",
        ] {
            assert!(matches!(unlit_with_ranges(name, raw)?.0, Cow::Borrowed(s) if s == raw));
        }
        for name in [
            "lesson.lno",
            ".lno",
            "a b.lno",
            "file:///lesson.lno?version=3#L2",
            "untitled:lesson.lno?version=3",
            "vscode-remote://host/lesson.lno#chapter",
        ] {
            assert!(prepare(name, raw.into()).is_err());
        }
        let ordinary = Path::new("note.lno#copy");
        assert!(!is_literate_path(ordinary));
        assert!(is_literate_path(Path::new("book#1.lno")));
        assert_eq!(prepare_path(ordinary, raw.into())?, raw);
        Ok(())
    }

    #[test]
    fn bird_lines_preserve_source_addresses() -> Result<(), String> {
        let source = "δ😀 # > ?\r\n\u{2003}\r\n>x : nat = 3\r\n>\t# π\r\n>\r\n>%check x : nat";
        let (masked, ranges) = unlit_with_ranges("file:///demo.lno", source)?;
        assert_eq!(source.len(), masked.len());
        assert_eq!(
            source.matches("\r\n").count(),
            masked.matches("\r\n").count()
        );
        assert!(masked.ends_with(" x : nat = 3\r\n \t# π\r\n \r\n %check x : nat"));
        let visible: Vec<_> = ranges.iter().map(|r| &source[r.clone()]).collect();
        assert_eq!(visible, ["x : nat = 3", "\t# π", "", "%check x : nat"]);
        let parser = load(source)?;
        let mut lines = Vec::new();
        for token in parser
            .tokens
            .iter()
            .filter(|t| !t.is_virtual() && !t.text.is_empty())
        {
            assert_eq!(token.text, &source[token.start..token.end]);
            lines.push(token.line);
        }
        assert_eq!(lines, [3, 3, 3, 3, 3, 6, 6, 6, 6]);
        Ok(())
    }

    #[test]
    fn blocks_and_birds_share_ordinary_layout() -> Result<(), String> {
        let src = "A data type.\n\n>%data bit : type where\n>\toff : bit\n>\ton : bit\n\
            \\begin{code} trailing text\n id : bit -> bit = x => x\n\\end{code} % prose\n\
            >%check id on : bit\n\nProse.";
        load(src)?;
        let block = "\\begin{code}\n%norm <1,2\n> : nat & nat\n\\end{code}";
        load(block)?;
        let (text, ranges) = unlit_with_ranges("one.lno", block)?;
        assert_eq!(&text[ranges[1].clone()], "> : nat & nat");
        assert!(load(">x : nat = 3\n> %check x : nat").is_err());
        assert!(load("Text without code").is_err());
        Ok(())
    }

    #[test]
    fn report_the_line_of_a_missing_marker_or_bad_delimiter() {
        for (input, n) in [
            ("text\n>x", 2),
            (">x\n  >text", 2),
            ("text\n>", 2),
            ("text\n\\end{code}ignored", 2),
            ("text\n\\begin{code}\n\\begin{code}", 3),
            ("text\n\\begin{code}\n >body\n \\end{code}", 2),
        ] {
            let err = prepare("a.lno", input.into()).unwrap_err();
            assert!(err.starts_with(&format!("line {n}:")), "{err}");
        }
    }
}
