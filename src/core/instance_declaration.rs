//! An instance supplies one closed dictionary in the class's field order.
use super::{class_declaration, HashMap, Id, Kernel, Node, Parser};

impl Parser {
    pub(super) fn lower_instance(
        &mut self,
        k: &mut Kernel,
        site: usize,
        ty: Id,
        methods: Vec<(usize, Id)>,
    ) -> Result<String, String> {
        // The parser has already consumed the block. Anchor failures
        // without a method site at the instance head.
        let end = self.at;
        self.at = site;
        let (family, carrier) = k.check_instance_head(ty)?;
        self.method_family = Some(family);
        let fields = k.class_methods(family).unwrap();
        let mut slots: HashMap<_, _> = fields
            .iter()
            .map(|(name, _)| (name.as_str(), None))
            .collect();
        for (at, rhs) in methods {
            let name = &self.tokens[at].text;
            let Some(slot) = slots.get_mut(name.as_str()) else {
                self.at = at;
                return Err(format!("unknown instance method {name}"));
            };
            if slot.replace((at, rhs)).is_some() {
                self.at = at;
                return Err(format!("duplicate instance method {name}"));
            }
        }
        let mut ordered = Vec::with_capacity(fields.len());
        for (name, domain) in fields {
            let (at, rhs) =
                slots[name.as_str()].ok_or_else(|| format!("missing instance method {name}"))?;
            ordered.push((at, rhs, *domain));
        }

        // Each field type is open in just the carrier. Elaborate in
        // the preceding scope, before this instance can be selected.
        let mut values = Vec::with_capacity(ordered.len());
        for &mut (at, rhs, ref mut domain) in &mut ordered {
            *domain = k.subst(*domain, carrier)?;
            let value = self.elaborate(k, rhs, Some(*domain)).map_err(|e| {
                self.at = at;
                format!("instance method {}: {e}", self.tokens[at].text)
            })?;
            values.push(value);
        }
        let bundle = class_declaration::bundle(k, &values, Node::Pair)?;
        let ctor = k.class_constructor(family).unwrap();
        let head = k.push(Node::App(ctor, carrier));
        let body = k.push(Node::App(head, bundle));
        if let Err(error) = k.check_closed(body, ty, true) {
            // Attribute a failed dictionary check only when a field
            // independently gives the same error under the remaining fuel.
            for ((at, _, expected), value) in ordered.into_iter().zip(values) {
                if k.check_budget().is_err() {
                    break;
                }
                if let Err(cause) = k.check_closed(value, expected, true) {
                    if cause == error {
                        self.at = at;
                        return Err(format!("instance method {}: {error}", self.tokens[at].text));
                    }
                    break;
                }
            }
            return Err(error);
        }
        k.register_instance(ty, body, &self.prefix)?;
        self.at = end;
        Ok(format!(
            "%instance {} {}",
            k.spelling(family).unwrap(),
            k.render(carrier, 8)
        ))
    }
}
