//! Offside rule for LF declarations, member blocks, case arms and local definitions.
//! Work on the lexer's real tokens, keeping source addresses untouched.
use super::{search_symbol, AtomOp, Token};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Separator {
    Declaration,
    Member,
    Members,
    Arm,
    Case,
    Open,
    Local,
    Close,
}

impl Separator {
    pub(super) fn description(self) -> &'static str {
        match self {
            Self::Declaration => "end of declaration",
            Self::Member => "end of member",
            Self::Members => "end of declaration block",
            Self::Arm => "next case arm",
            Self::Case => "end of case",
            Self::Open => "start of local declarations",
            Self::Local => "end of local declaration",
            Self::Close => "end of local declarations",
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Block {
    File,
    Members,
    Arms,
    Group(u8),
    Let,
    Where,
}

struct Frame {
    block: Block,
    column: usize,
    // "of" is a common family name. Recognize it as a block opener only
    // after the subject atom and the optional motive atom of a case.
    heads: Vec<usize>,
}

#[derive(Clone, Copy, Default, PartialEq)]
enum Header {
    #[default]
    Ordinary,
    Members,
    Search,
    Mode,
    Termination,
}

enum QueryPart {
    First,
    Head,
    Arguments,
}

#[derive(Default)]
pub(super) struct Layout {
    query: Option<QueryPart>,
    stack: Vec<Frame>,
    pending: Option<Block>,
    header: Header,
}

fn insert(tokens: &mut Vec<Token>, separator: Separator) {
    let text = match separator {
        Separator::Case => "end",
        Separator::Members => "%end",
        Separator::Arm => "|",
        Separator::Open => "%locals",
        Separator::Close => "%done",
        Separator::Member | Separator::Declaration | Separator::Local => ".",
    };
    let last = tokens.last().unwrap();
    tokens.push(Token {
        case_keyword: false,
        public_marker: false,
        text: text.into(),
        start: last.end,
        end: last.end,
        line: last.line,
        separator: Some(separator),
        local: None,
    });
}

impl Layout {
    pub(super) fn labels(&self) -> bool {
        self.header == Header::Mode
    }

    fn close(&mut self, tokens: &mut Vec<Token>) {
        match self.stack.pop().unwrap().block {
            Block::Arms => insert(tokens, Separator::Case),
            Block::Members => {
                insert(tokens, Separator::Member);
                insert(tokens, Separator::Members);
            }
            Block::Let | Block::Where => {
                insert(tokens, Separator::Local);
                insert(tokens, Separator::Close);
            }
            Block::File => insert(tokens, Separator::Declaration),
            Block::Group(_) => (),
        }
    }

    // Decide declaration start before scanning the next word. This is
    // what distinguishes %query from a continued modulo operation and
    // disables %mode labels before the following linear arrow.
    pub(super) fn before(
        &mut self,
        tokens: &mut Vec<Token>,
        line: usize,
        column: usize,
        text: &str,
    ) -> Result<bool, String> {
        if self.stack.is_empty() {
            self.stack.push(Frame {
                block: Block::File,
                column,
                heads: Vec::new(),
            });
            return Ok(true);
        }
        if let Some(block) = self.pending.take() {
            if column <= self.stack.last().unwrap().column {
                return Err(format!("line {line}: expected an indented block"));
            }
            if matches!(block, Block::Let | Block::Where) {
                insert(tokens, Separator::Open);
            }
            self.stack.push(Frame {
                block,
                column,
                heads: Vec::new(),
            });
            return Ok(false);
        }
        // An in closes the innermost let including any trailing case
        // or where, without crossing an enclosing delimiter.
        if text == "in" && matches!(self.header, Header::Ordinary | Header::Members) {
            while matches!(self.stack.last().unwrap().block, Block::Arms | Block::Where) {
                self.close(tokens);
            }
            if self.stack.last().unwrap().block == Block::Let {
                self.close(tokens);
                return Ok(false);
            }
        }
        // A case can end before a closing delimiter, a sibling field,
        // the type of a checked judgment, or the equation's where.
        if matches!(text, ")" | "]" | "}" | "," | ":" | "|" | "where")
            || text == ">" && self.header != Header::Search
        {
            while self.stack.last().unwrap().block == Block::Arms {
                self.close(tokens);
            }
        }
        if tokens.last().unwrap().line == line {
            return Ok(false);
        }
        loop {
            let frame = self.stack.last_mut().unwrap();
            if matches!(frame.block, Block::Group(_)) || column > frame.column {
                return Ok(false);
            }
            if column == frame.column {
                frame.heads.clear();
                insert(
                    tokens,
                    match frame.block {
                        Block::Arms => Separator::Arm,
                        Block::File => Separator::Declaration,
                        Block::Members => Separator::Member,
                        Block::Let | Block::Where => Separator::Local,
                        Block::Group(_) => unreachable!(),
                    },
                );
                if frame.block == Block::File {
                    self.header = Header::Ordinary;
                    return Ok(true);
                }
                return Ok(false);
            }
            if frame.block == Block::File {
                return Err(format!(
                    "line {line}: declaration starts before the first column"
                ));
            }
            self.close(tokens);
        }
    }

    pub(super) fn token(&mut self, token: &mut Token, first: bool) {
        let text = token.text.as_str();
        if first {
            self.query = (text == "%query").then_some(QueryPart::First);
            self.header = match text {
                "%data" | "%class" | "%instance" => Header::Members,
                "%mode" | "%covers" => Header::Mode,
                "%terminates" => Header::Termination,
                "%rule" | "%query" => Header::Search,
                _ => Header::Ordinary,
            };
        }
        if !first && self.stack.len() == 1 {
            if let Some(part) = &mut self.query {
                match part {
                    QueryPart::First if text == "all" => *part = QueryPart::Head,
                    QueryPart::First | QueryPart::Head => *part = QueryPart::Arguments,
                    // The right side of an infix query begins a new
                    // expression. A name there is not a marker.
                    QueryPart::Arguments if super::precedence(text) != 0 => self.query = None,
                    QueryPart::Arguments => token.public_marker = text == "public",
                }
            }
        }
        // Mode and termination labels can have the same spelling as
        // keywords, including in, let and where.
        if !matches!(
            self.header,
            Header::Mode | Header::Termination | Header::Search
        ) {
            match text {
                "where"
                    if self.header == Header::Members
                        && self.stack.last().unwrap().block == Block::File =>
                {
                    self.pending = Some(Block::Members);
                    self.header = Header::Ordinary;
                    return;
                }
                "let" | "where" => {
                    self.pending = Some(if text == "let" {
                        Block::Let
                    } else {
                        Block::Where
                    });
                    return;
                }
                _ => (),
            }
        }
        let frame = self.stack.last_mut().unwrap();
        if let Some(need) = frame.heads.last_mut() {
            if *need == 0 {
                if text == "of" {
                    token.case_keyword = true;
                    self.pending = Some(Block::Arms);
                    frame.heads.pop();
                    return;
                }
                if text == "return" {
                    token.case_keyword = true;
                    *need = 1;
                    return;
                }
                frame.heads.pop();
            } else {
                // Prefix forms consume atoms. Grouped subexpressions are
                // each a single atom here and have their own frame below.
                *need -= 1;
                if text == "-" {
                    *need += 1;
                } else if self.header != Header::Search || !search_symbol(text) {
                    *need += match AtomOp::read(text) {
                        Some(AtomOp::One(_)) => 1,
                        Some(AtomOp::Two(_)) => 2,
                        Some(AtomOp::Three(_)) => 3,
                        None => 0,
                    };
                }
            }
        }
        let close = match text {
            "(" => b')',
            "[" => b']',
            "{" => b'}',
            "<" if self.header != Header::Search => b'>',
            "case" if !matches!(self.header, Header::Mode | Header::Termination) => {
                frame.heads.push(1);
                return;
            }
            _ => {
                if let Block::Group(c) = frame.block {
                    if text.as_bytes() == [c] {
                        self.stack.pop();
                    }
                }
                return;
            }
        };
        let column = frame.column;
        self.stack.push(Frame {
            block: Block::Group(close),
            column,
            heads: Vec::new(),
        });
    }

    pub(super) fn finish(mut self, tokens: &mut Vec<Token>) {
        while !self.stack.is_empty() {
            self.close(tokens);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Kernel, Parser};

    #[test]
    fn boundaries_preserve_source_coordinates() -> Result<(), String> {
        let src = "\t%mode M::p +in -out # λ\r\n\r\n        f : (0 x : nat) ->\n\t  nat -o nat\n\t%query p (7\n%3)";
        let p = Parser::new(src)?;
        let mut last = 0;
        let mut ends = Vec::new();
        for t in &p.tokens {
            if t.is_virtual() {
                assert!(t.ends_declaration());
                assert_eq!((t.start, t.end), (last, last));
                ends.push(t.line);
            } else {
                assert_eq!(&src[t.start..t.end], t.text);
                last = t.end;
            }
        }
        assert_eq!(ends, [1, 4, 6]);
        assert_eq!(
            p.tokens.iter().map(|t| t.text.as_str()).collect::<Vec<_>>(),
            [
                "%mode", "M::p", "+", "in", "-", "out", ".", "f", ":", "(", "0", "x", ":", "nat",
                ")", "->", "nat", "-o", "nat", ".", "%query", "p", "(", "7", "%", "3", ")", ".",
                ""
            ]
        );
        assert!(p.tokens[6].ends_declaration() && !p.tokens[15].is_virtual());
        Ok(())
    }

    #[test]
    fn nested_case_heads_and_contextual_names() -> Result<(), String> {
        let src = r#"
            %use lists
            %data flag : type where
              on : flag
              off : flag
            of : flag = on
            end = 1
            nested : flag = case case of of
                on => off
                off => on
              of
                off => on
                on => off
            pair : flag & flag = <case of of
              on => on
              off => off, nested>
            value : nat = case fst pair of
              on => add 2 end
              off => 0
            xs = [case on of
              on => 1
              off => 0 | []]
            %check value : nat"#;
        Parser::new(src)?.run(&mut Kernel::new(100_000), false)?;
        Ok(())
    }

    #[test]
    fn old_separators_and_incomplete_arms_are_errors() {
        for src in [
            "x : nat.",
            "x : (0 y : nat)\n  nat",
            "%data b : type where\n  on : b\n%end",
            "%data b : type where on : b\nx = case on of | on => on",
            "%data b : type where on : b\nx = case on of on => on end",
            "%data b : type where on : b\nend = on\nx = case on of on =>",
        ] {
            assert!(
                Parser::new(src)
                    .and_then(|mut p| p.run(&mut Kernel::new(10_000), false))
                    .is_err(),
                "{src}"
            );
        }
    }

    #[test]
    fn local_boundaries_are_not_declarations() -> Result<(), String> {
        let p = Parser::new(
            "f x = let\n  y = case of return of of\n    red => of\n    blue => z\n    where z = of\n in y\nnext = 1",
        )?;
        let keywords: Vec<_> = p
            .tokens
            .iter()
            .filter(|t| t.is_case_keyword())
            .map(|t| t.text.as_str())
            .collect();
        assert_eq!(keywords, ["return", "of"]);
        let markers: Vec<_> = p
            .tokens
            .iter()
            .filter(|t| t.is_virtual())
            .map(|t| t.text.as_str())
            .collect();
        assert_eq!(
            markers,
            ["%locals", "|", "end", "%locals", ".", "%done", ".", "%done", ".", "."]
        );
        assert_eq!(p.tokens.iter().filter(|t| t.ends_declaration()).count(), 2);
        Ok(())
    }

    #[test]
    fn kinds_allow_local_definitions_and_labels_do_not_open_cases() -> Result<(), String> {
        let src = r#"
            %data d : let a = t where t = nat in a -> type where
              z : d 0
            r : nat -> nat -> nat -> type
            %mode r +case +x +of
            %terminates {case x of} (r case x of)
            same : r X X X"#;
        Parser::new(src)?.run(&mut Kernel::new(100_000), false)?;
        Ok(())
    }

    #[test]
    fn method_blocks_keep_their_own_scopes() -> Result<(), String> {
        let src = r#"
            %data color : type where
              red : color
              blue : color
            %class action a where
              start : a
              step : a -o a
            %instance action color where
              step x = case x of
                red => blue
                blue => red
              start = seed
                where seed = let x = red in x
            %check step start : color"#;
        let mut p = Parser::new(src)?;
        let mut k = Kernel::new(200_000);
        p.decl(&mut k)?;
        p.decl(&mut k)?;
        let param = p.tokens.iter().position(|t| t.text == "a").unwrap();
        assert!(p
            .tokens
            .iter()
            .filter(|t| t.text == "a")
            .all(|t| t.local == Some(param)));
        assert_eq!(p.members.len(), 2);
        p.decl(&mut k)?;
        assert_eq!(p.members.len(), 2);
        assert_eq!(p.peek(), "%check");
        p.decl(&mut k)?;
        Ok(())
    }

    #[test]
    fn methods_require_signatures_and_anonymous_instance_equations() {
        for (src, expected) in [
            ("%class action a where", "at least one method"),
            ("%class action a where\n  first = 1", "expected ':'"),
            ("%instance chosen : action nat where\n  first = 1", "without a name"),
            ("%class action a where\n  step : a -> a\n%instance action nat where\n  step x x = x", "duplicate equation argument"),
        ] {
            let error = Parser::new(src)
                .and_then(|mut p| p.run(&mut Kernel::new(100_000), false))
                .unwrap_err();
            assert!(error.contains(expected), "{src}: {error}");
        }
    }

    #[test]
    fn recover_skips_the_entire_data_block() -> Result<(), String> {
        let mut parser =
            Parser::new("%data b : type where\n  bad : missing\n  later : nat\nnext = 3")?;
        let mut k = Kernel::new(10_000);
        assert!(parser.decl(&mut k).is_err());
        parser.recover(0);
        assert_eq!(parser.peek(), "next");
        Ok(())
    }
}
