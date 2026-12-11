//! Case generator for the Contract differential tests
//! (`spec/contract-difftest.md`). A case is a function of a seed: a small
//! deterministic RNG drives the choices, so a failing seed replays exactly.

use serde_json::{json, Map, Value};

use crate::contract::ContractCase;

#[derive(Clone, Copy, Debug)]
pub enum GenKind {
    /// A schema that is syntactically valid by construction (`parse`).
    Parse,
    /// A valid schema with a few characters edited (`parse`).
    ParseMutated,
    /// A schema, data that mostly conforms to it (zero to three faults), and a
    /// target (`validate`). Which error is reported first is unspecified, so
    /// only the verdict is compared.
    Validate,
    /// Like `Validate`, but with exactly one fault, so the error path is
    /// determined and compared too.
    ValidateSingle,
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

const FIELD_NAMES: &[&str] = &[
    "name", "title", "type", "string", "integer", "bool", "scalar", "items", "user", "a", "b", "userId",
    "created_at", "x1", "count", "tags",
];
const TYPE_NAMES: &[&str] = &["User", "Comment", "A", "B", "Node", "T1"];
const SCALARS: &[&str] = &["string", "integer", "bool", "scalar"];
const MODIFIERS: &[&str] = &["", "", "?", "!"];

#[derive(Clone, Debug)]
enum Ty {
    Scalar(&'static str, &'static str),
    Ref(String),
    Array(Box<Ty>),
    Obj(Vec<Fld>),
}

#[derive(Clone, Debug)]
struct Fld {
    marker: Option<char>,
    name: String,
    ty: Ty,
    next: Option<Ty>,
}

#[derive(Clone, Debug)]
struct TypeDef {
    marker: Option<char>,
    name: String,
    fields: Vec<Fld>,
}

#[derive(Clone, Debug)]
struct Schema {
    types: Vec<TypeDef>,
    root: Vec<Fld>,
}

struct Gen {
    rng: Rng,
    /// Types that a field may refer to directly. Direct references are acyclic
    /// (a type refers only to later types), so that finite valid data exists;
    /// a cycle goes through an array (`[]T`), which may be empty.
    direct: Vec<String>,
    /// Types that an array item may refer to (any type).
    any: Vec<String>,
    markers: bool,
}

impl Gen {
    fn scalar(&mut self) -> Ty {
        Ty::Scalar(*self.rng.pick(SCALARS), *self.rng.pick(MODIFIERS))
    }

    fn ty(&mut self, depth: usize, allow_obj: bool) -> Ty {
        let roll = self.rng.below(10);
        match roll {
            0..=3 => self.scalar(),
            4 | 5 if !self.direct.is_empty() => Ty::Ref(self.rng.pick(&self.direct).clone()),
            6 | 7 if depth < 2 => {
                let item = match self.rng.below(4) {
                    0 if !self.any.is_empty() => Ty::Ref(self.rng.pick(&self.any).clone()),
                    1 if depth < 1 => {
                        let n = 1 + self.rng.below(2);
                        Ty::Obj(self.fields(depth + 1, n))
                    }
                    _ => self.scalar(),
                };
                Ty::Array(Box::new(item))
            }
            8 | 9 if allow_obj && depth < 2 => {
                let n = 1 + self.rng.below(2);
                Ty::Obj(self.fields(depth + 1, n))
            }
            _ => self.scalar(),
        }
    }

    fn fields(&mut self, depth: usize, n: usize) -> Vec<Fld> {
        let mut out: Vec<Fld> = Vec::new();
        for _ in 0..n {
            let name = self.rng.pick(FIELD_NAMES).to_string();
            if out.iter().any(|f| f.name == name) {
                continue;
            }
            let marker = if self.markers && self.rng.chance(35) {
                Some(*self.rng.pick(&['+', '-', '*']))
            } else {
                None
            };
            let ty = self.ty(depth, true);
            let (ty, next) = match marker {
                Some('*') => {
                    // A changed field names two types; a block cannot be one of them.
                    let a = self.non_obj(depth);
                    let b = self.non_obj(depth);
                    (a, Some(b))
                }
                _ => (ty, None),
            };
            out.push(Fld { marker, name, ty, next });
        }
        out
    }

    fn non_obj(&mut self, depth: usize) -> Ty {
        loop {
            let t = self.ty(depth, false);
            if !matches!(t, Ty::Obj(_)) {
                return t;
            }
        }
    }

    fn schema(&mut self) -> Schema {
        let n_types = self.rng.below(3);
        let names: Vec<String> = TYPE_NAMES[..n_types.min(TYPE_NAMES.len())].iter().map(|s| s.to_string()).collect();
        self.any = names.clone();
        let mut types = Vec::new();
        for (i, name) in names.iter().enumerate() {
            self.direct = names[i + 1..].to_vec();
            let marker = if self.markers && self.rng.chance(25) {
                Some(*self.rng.pick(&['+', '-']))
            } else {
                None
            };
            let n = 1 + self.rng.below(3);
            let fields = self.fields(1, n);
            types.push(TypeDef { marker, name: name.clone(), fields });
        }
        self.direct = names;
        let n = 1 + self.rng.below(4);
        let root = self.fields(0, n);
        Schema { types, root }
    }
}

struct Printer<'a> {
    rng: &'a mut Rng,
    nl: &'static str,
    indent_unit: &'static str,
    noisy: bool,
    out: String,
}

impl Printer<'_> {
    fn ty(&self, t: &Ty, depth: usize) -> String {
        match t {
            Ty::Scalar(s, m) => format!("{s}{m}"),
            Ty::Ref(n) => n.clone(),
            Ty::Array(item) => match &**item {
                Ty::Obj(fs) => format!("[]{}", self.block(fs, depth)),
                other => format!("[]{}", self.ty(other, depth)),
            },
            Ty::Obj(fs) => self.block(fs, depth),
        }
    }

    fn block(&self, fields: &[Fld], depth: usize) -> String {
        let mut s = format!("{{{}", self.nl);
        let mut p = Printer { rng: &mut Rng(depth as u64), nl: self.nl, indent_unit: self.indent_unit, noisy: false, out: String::new() };
        for f in fields {
            p.field(f, depth + 1);
        }
        s.push_str(&p.out);
        s.push_str(&self.indent_unit.repeat(depth));
        s.push('}');
        s
    }

    fn field(&mut self, f: &Fld, depth: usize) {
        if self.noisy && self.rng.chance(15) {
            self.out.push_str(&format!("{}# comment{}", self.indent_unit.repeat(depth), self.nl));
        }
        if self.noisy && self.rng.chance(10) {
            self.out.push_str(self.nl);
        }
        self.out.push_str(&self.indent_unit.repeat(depth));
        if let Some(m) = f.marker {
            self.out.push(m);
            self.out.push(' ');
        }
        self.out.push_str(&f.name);
        match &f.ty {
            Ty::Obj(fs) if f.next.is_none() => {
                self.out.push(' ');
                let b = self.block(fs, depth);
                self.out.push_str(&b);
            }
            t => {
                let colon = if self.noisy && self.rng.chance(15) { " : " } else { ": " };
                self.out.push_str(colon);
                let s = self.ty(t, depth);
                self.out.push_str(&s);
                if let Some(n) = &f.next {
                    let s = self.ty(n, depth);
                    self.out.push_str(" -> ");
                    self.out.push_str(&s);
                }
            }
        }
        if self.noisy && self.rng.chance(10) {
            self.out.push_str("  # trailing");
        }
        self.out.push_str(self.nl);
    }
}

fn render(schema: &Schema, rng: &mut Rng) -> String {
    let nl = if rng.chance(15) { "\r\n" } else { "\n" };
    let indent_unit = if rng.chance(15) { "\t" } else { "  " };
    let noisy = rng.chance(40);
    let mut rng2 = Rng(rng.next());
    let mut p = Printer { rng: &mut rng2, nl, indent_unit, noisy, out: String::new() };
    for t in &schema.types {
        if let Some(m) = t.marker {
            p.out.push(m);
            p.out.push(' ');
        }
        p.out.push_str(&format!("type {} ", t.name));
        let b = p.block(&t.fields, 0);
        p.out.push_str(&b);
        p.out.push_str(nl);
    }
    for f in &schema.root {
        p.field(f, 0);
    }
    p.out
}

/// A few character edits of a text.
fn mutate(text: &str, rng: &mut Rng) -> String {
    let pool: Vec<char> = "{}[]:?!+-*>#,. \t\nAZaz09_\"'/=".chars().collect();
    let mut chars: Vec<char> = text.chars().collect();
    for _ in 0..1 + rng.below(3) {
        if chars.is_empty() {
            chars.push(*rng.pick(&pool));
            continue;
        }
        let i = rng.below(chars.len());
        match rng.below(4) {
            0 => {
                chars.remove(i);
            }
            1 => chars.insert(i, *rng.pick(&pool)),
            2 => chars[i] = *rng.pick(&pool),
            _ => {
                let c = chars[i];
                chars.insert(i, c);
            }
        }
    }
    chars.into_iter().collect()
}

// ---------------------------------------------------------------- data

fn type_fields<'a>(schema: &'a Schema, name: &str) -> Option<&'a TypeDef> {
    schema.types.iter().find(|t| t.name == name)
}

fn scalar_value(t: &str, m: &str, rng: &mut Rng) -> Value {
    if m == "?" && rng.chance(25) {
        return Value::Null;
    }
    let string = |rng: &mut Rng| -> Value {
        if m == "!" {
            json!(*rng.pick(&["a", "hello"]))
        } else {
            json!(*rng.pick(&["", "a", "hello"]))
        }
    };
    let integer = |rng: &mut Rng| json!(*rng.pick(&[0i64, 1, -5, 9007199254740991]));
    match t {
        "string" => string(rng),
        "integer" => integer(rng),
        "bool" => json!(rng.chance(50)),
        _ => {
            if rng.chance(50) {
                string(rng)
            } else {
                integer(rng)
            }
        }
    }
}

fn value_of(schema: &Schema, ty: &Ty, next: bool, depth: usize, rng: &mut Rng) -> Value {
    match ty {
        Ty::Scalar(t, m) => scalar_value(t, m, rng),
        Ty::Ref(name) => match type_fields(schema, name) {
            Some(t) => object_of(schema, &t.fields, next, depth + 1, rng),
            None => json!({}),
        },
        Ty::Array(item) => {
            let n = if depth >= 4 { 0 } else { rng.below(3) };
            Value::Array((0..n).map(|_| value_of(schema, item, next, depth + 1, rng)).collect())
        }
        Ty::Obj(fs) => object_of(schema, fs, next, depth + 1, rng),
    }
}

fn object_of(schema: &Schema, fields: &[Fld], next: bool, depth: usize, rng: &mut Rng) -> Value {
    let mut map = Map::new();
    for f in fields {
        let ty = match (f.marker, next) {
            (None, _) | (Some('-'), false) | (Some('+'), true) => Some(&f.ty),
            (Some('*'), false) => Some(&f.ty),
            (Some('*'), true) => f.next.as_ref(),
            _ => None,
        };
        if let Some(ty) = ty {
            map.insert(f.name.clone(), value_of(schema, ty, next, depth, rng));
        }
    }
    Value::Object(map)
}

/// Replaces, removes or adds something at a random place.
fn damage(value: &mut Value, rng: &mut Rng) {
    let junk = [json!(null), json!(0), json!(""), json!("x"), json!(true), json!([]), json!({}), json!(1.5), json!(9007199254740992i64), json!(-1)];
    match value {
        Value::Object(map) if !map.is_empty() && rng.chance(70) => {
            let keys: Vec<String> = map.keys().cloned().collect();
            let key = rng.pick(&keys).clone();
            match rng.below(3) {
                0 => {
                    map.remove(&key);
                }
                1 => {
                    map.insert(key, rng.pick(&junk).clone());
                }
                _ => damage(map.get_mut(&key).unwrap(), rng),
            }
        }
        Value::Array(items) if !items.is_empty() && rng.chance(70) => {
            let i = rng.below(items.len());
            if rng.chance(50) {
                items[i] = rng.pick(&junk).clone();
            } else {
                damage(&mut items[i], rng);
            }
        }
        Value::Object(map) => {
            map.insert("extra".into(), rng.pick(&junk).clone());
        }
        other => *other = rng.pick(&junk).clone(),
    }
}

/// Builds a case from a seed.
pub fn case_from_seed(seed: u64, kind: GenKind) -> ContractCase {
    let mut rng = Rng(seed);
    let markers = !matches!(kind, GenKind::Validate | GenKind::ValidateSingle) || rng.chance(50);
    let mut g = Gen { rng: Rng(rng.next()), direct: Vec::new(), any: Vec::new(), markers };
    let schema = g.schema();
    let text = render(&schema, &mut rng);
    match kind {
        GenKind::Parse => ContractCase::parse(text),
        GenKind::ParseMutated => {
            let mutated = mutate(&text, &mut rng);
            if rng.chance(15) {
                // Bytes that are not valid UTF-8, placed at a random byte.
                let mut bytes = mutated.into_bytes();
                let junk: &[&[u8]] = &[&[0xFF], &[0xC3], &[0xC0, 0x80], &[0xED, 0xA0, 0x80], &[0xF4, 0x90, 0x80, 0x80], &[0x80], &[0xE3, 0x81]];
                let at = rng.below(bytes.len() + 1);
                let junk = rng.pick(junk);
                bytes.splice(at..at, junk.iter().copied());
                ContractCase::parse_bytes(&bytes)
            } else {
                ContractCase::parse(mutated)
            }
        }
        GenKind::Validate | GenKind::ValidateSingle => {
            let next = rng.chance(50);
            let mut data = object_of(&schema, &schema.root, next, 0, &mut rng);
            let faults = match kind {
                GenKind::ValidateSingle => 1,
                _ => rng.below(4),
            };
            for _ in 0..faults {
                damage(&mut data, &mut rng);
            }
            ContractCase::validate(text, data, if next { "next" } else { "current" })
        }
    }
}
