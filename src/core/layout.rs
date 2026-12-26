//! Offside rule for LF declarations, data constructors and case arms.
//! Work on the lexer's real tokens, keeping source addresses untouched.
use super::{search_symbol, AtomOp, Token};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Separator {
    Declaration,
    Constructor,
    Data,
    Arm,
    Case,
}

impl Separator {
    pub(super) fn description(self) -> &'static str {
        match self {
            Self::Declaration => "end of declaration",
            Self::Constructor => "end of constructor",
            Self::Data => "end of data declaration",
            Self::Arm => "next case arm",
            Self::Case => "end of case",
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Block {
    File,
    Data,
    Arms,
    Group(u8),
}

struct Frame {
    block: Block,
    column: usize,
    // "of" is a common family name. Recognize it as a block opener only
    // after the subject atom and the optional motive atom of a case.
    heads: Vec<usize>,
}

#[derive(Default)]
pub(super) struct Layout {
    stack: Vec<Frame>,
    pending: Option<Block>,
    kind: Option<usize>,
    search: bool,
    pub(super) labels: bool,
}

fn insert(tokens: &mut Vec<Token>, separator: Separator) {
    let text = match separator {
        Separator::Case => "end",
        Separator::Data => "%end",
        Separator::Arm => "|",
        Separator::Constructor | Separator::Declaration => ".",
    };
    let last = tokens.last().unwrap();
    tokens.push(Token {
        text: text.into(),
        start: last.end,
        end: last.end,
        line: last.line,
        separator: Some(separator),
        local: None,
    });
}

impl Layout {
    fn close(&mut self, tokens: &mut Vec<Token>) {
        match self.stack.pop().unwrap().block {
            Block::Arms => insert(tokens, Separator::Case),
            Block::Data => {
                insert(tokens, Separator::Constructor);
                insert(tokens, Separator::Data);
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
        first: u8,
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
            self.stack.push(Frame {
                block,
                column,
                heads: Vec::new(),
            });
            return Ok(false);
        }
        // A case expression can be the last argument in a group, a
        // pair component, or the proof in a checked judgment.
        if matches!(first, b')' | b']' | b'}' | b',' | b':' | b'|') || first == b'>' && !self.search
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
                        Block::Data => Separator::Constructor,
                        Block::Group(_) => unreachable!(),
                    },
                );
                if frame.block == Block::File {
                    self.labels = false;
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

    pub(super) fn token(&mut self, text: &str, first: bool, index: usize) {
        if first {
            // Pass the family name, colon and at least one kind atom.
            self.kind = (text == "%data").then_some(index + 4);
            self.search = matches!(text, "%rule" | "%query");
            self.labels = matches!(text, "%mode" | "%covers");
        }
        let frame = self.stack.last_mut().unwrap();
        if frame.block == Block::File && text == "where" && self.kind.is_some_and(|at| index >= at)
        {
            self.kind = None;
            self.pending = Some(Block::Data);
            return;
        }

        if let Some(need) = frame.heads.last_mut() {
            if *need == 0 {
                if text == "of" {
                    self.pending = Some(Block::Arms);
                    frame.heads.pop();
                    return;
                }
                if text == "return" {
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
                } else if !self.search || !search_symbol(text) {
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
            "<" if !self.search => b'>',
            "case" => {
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
        let src = "\t%mode M::p +in -out # λ\r\n\r\n        f : pi (0 x : nat).\n\t  nat -o nat\n\t%query p (7\n%3)";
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
                "%mode", "M::p", "+", "in", "-", "out", ".", "f", ":", "pi", "(", "0", "x", ":",
                "nat", ")", ".", "nat", "-o", "nat", ".", "%query", "p", "(", "7", "%", "3", ")",
                ".", ""
            ]
        );
        assert!(!p.tokens[6].same_syntax(&p.tokens[16]));
        Ok(())
    }

    #[test]
    fn nested_case_heads_and_contextual_names() -> Result<(), String> {
        let src = r#"
            %use lists
            %data where : type where
              on : where
              off : where
            of : where = on
            end = 1
            nested : where = case case of of
                on => off
                off => on
              of
                off => on
                on => off
            pair : where & where = <case of of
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
            "x : pi (0 y : nat)\n  nat",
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
