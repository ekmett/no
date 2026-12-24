//! JSON for the stdio protocol. The input owns a flat tree so a client
//! configuration never makes destruction recursive. Index 0 means absent.
pub fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            _ if (c as u32) < 32 => out.push_str(&format!("\\u{:04x}", c as u32)),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

enum Item {
    Null,
    Bool(bool),
    Number(String),
    Text(String),
    List(Vec<usize>),
    Map(Vec<(String, usize)>),
}

pub struct Json {
    items: Vec<Item>,
    pub root: usize,
}

impl Json {
    pub fn parse(s: &str) -> Option<Self> {
        let mut p = Reader {
            s,
            at: 0,
            items: vec![Item::Null],
        };
        let root = p.value(0)?;
        p.space();
        if p.at != s.len() {
            return None;
        }
        Some(Self {
            items: p.items,
            root,
        })
    }
    pub fn object(&self, id: usize) -> bool {
        matches!(self.items[id], Item::Map(_))
    }
    pub fn key(&self, id: usize, k: &str) -> usize {
        if let Item::Map(fields) = &self.items[id] {
            for (name, v) in fields.iter().rev() {
                if k == name {
                    return *v;
                }
            }
        }
        0
    }
    pub fn path(&self, mut id: usize, keys: &[&str]) -> usize {
        for k in keys {
            id = self.key(id, k);
        }
        id
    }
    pub fn str(&self, id: usize) -> Option<&str> {
        match &self.items[id] {
            Item::Text(s) => Some(s),
            _ => None,
        }
    }
    pub fn field(&self, id: usize, k: &str) -> Option<&str> {
        self.str(self.key(id, k))
    }
    pub fn yes(&self, id: usize) -> bool {
        matches!(self.items[id], Item::Bool(true))
    }
    pub fn int(&self, id: usize) -> Option<i32> {
        match &self.items[id] {
            Item::Number(n) => n.parse().ok(),
            _ => None,
        }
    }
    pub fn list(&self, id: usize) -> Option<&[usize]> {
        match &self.items[id] {
            Item::List(xs) => Some(xs),
            _ => None,
        }
    }
    pub fn request_id(&self, id: usize) -> Option<String> {
        match &self.items[id] {
            Item::Text(s) => Some(quote(s)),
            _ => self.int(id).map(|i| i.to_string()),
        }
    }
}

struct Reader<'a> {
    s: &'a str,
    at: usize,
    items: Vec<Item>,
}
impl Reader<'_> {
    fn peek(&self) -> u8 {
        self.s.as_bytes().get(self.at).copied().unwrap_or(0)
    }
    fn eat(&mut self, c: u8) -> bool {
        if self.peek() != c {
            return false;
        }
        self.at += 1;
        true
    }
    fn space(&mut self) {
        while matches!(self.peek(), b' ' | b'\r' | b'\n' | b'\t') {
            self.at += 1;
        }
    }
    fn hex(&mut self) -> Option<u32> {
        let mut n = 0;
        for _ in 0..4 {
            n = 16 * n + (self.peek() as char).to_digit(16)?;
            self.at += 1;
        }
        Some(n)
    }
    fn string(&mut self) -> Option<String> {
        if !self.eat(b'"') {
            return None;
        }
        let mut s = String::new();
        loop {
            let i = self.at;
            while self.peek() >= 32 && self.peek() != b'"' && self.peek() != b'\\' {
                self.at += 1;
            }
            s.push_str(&self.s[i..self.at]);
            if self.eat(b'"') {
                return Some(s);
            }
            if !self.eat(b'\\') {
                return None;
            }
            let e = self.peek();
            self.at += 1;
            s.push(match e {
                b'"' | b'\\' | b'/' => e as char,
                b'r' => '\r',
                b'n' => '\n',
                b't' => '\t',
                b'f' => '\x0c',
                b'b' => '\x08',
                b'u' => {
                    let mut n = self.hex()?;
                    if (0xd800..=0xdbff).contains(&n) {
                        if !(self.eat(b'\\') && self.eat(b'u')) {
                            return None;
                        }
                        let m = self.hex()?;
                        if !(0xdc00..=0xdfff).contains(&m) {
                            return None;
                        }
                        n = 0x10000 + ((n - 0xd800) << 10) + (m - 0xdc00);
                    }
                    char::from_u32(n)?
                }
                _ => return None,
            });
        }
    }
    fn digits(&mut self) -> Option<()> {
        let a = self.at;
        while self.peek().is_ascii_digit() {
            self.at += 1;
        }
        if a == self.at {
            None
        } else {
            Some(())
        }
    }
    fn number(&mut self) -> Option<Item> {
        let i = self.at;
        self.eat(b'-');
        if !self.eat(b'0') {
            self.digits()?;
        }
        if self.eat(b'.') {
            self.digits()?;
        }
        if self.eat(b'e') || self.eat(b'E') {
            if !self.eat(b'+') {
                self.eat(b'-');
            }
            self.digits()?;
        }
        Some(Item::Number(self.s[i..self.at].to_string()))
    }
    fn value(&mut self, depth: usize) -> Option<usize> {
        if depth > 128 || self.items.len() > 500_000 {
            return None;
        }
        self.space();
        let item = if self.eat(b'{') {
            let mut fields = Vec::new();
            self.space();
            if !self.eat(b'}') {
                loop {
                    self.space();
                    let key = self.string()?;
                    self.space();
                    if !self.eat(b':') {
                        return None;
                    }
                    fields.push((key, self.value(depth + 1)?));
                    self.space();
                    if self.eat(b'}') {
                        break;
                    }
                    if !self.eat(b',') {
                        return None;
                    }
                }
            }
            Item::Map(fields)
        } else if self.eat(b'[') {
            let mut xs = Vec::new();
            self.space();
            if !self.eat(b']') {
                loop {
                    xs.push(self.value(depth + 1)?);
                    self.space();
                    if self.eat(b']') {
                        break;
                    }
                    if !self.eat(b',') {
                        return None;
                    }
                }
            }
            Item::List(xs)
        } else if self.peek() == b'"' {
            Item::Text(self.string()?)
        } else if self.s[self.at..].starts_with("true") {
            self.at += 4;
            Item::Bool(true)
        } else if self.s[self.at..].starts_with("false") {
            self.at += 5;
            Item::Bool(false)
        } else if self.s[self.at..].starts_with("null") {
            self.at += 4;
            Item::Null
        } else {
            self.number()?
        };
        let id = self.items.len();
        self.items.push(item);
        Some(id)
    }
}
