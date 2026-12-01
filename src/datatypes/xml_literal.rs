//! `rdf:XMLLiteral` (TASK-222). A value is the canonical form of the XML of the literal, so two
//! lexical forms that differ only in the spelling of tags (attribute order, space inside a tag,
//! `<br/>` against `<br></br>`, quotes, character references) are one value, while the text
//! between tags counts in full (whitespace there is significant). The value space has no facets:
//! a value is equal only to itself, as for the datatypes Pellet does not know.
//!
//! Pellet has no such datatype: it takes the literal as an opaque string, so it fails W3C test
//! `WebOnt-miscellaneous-202` (docs/deviations.md). The canonical form is a small subset of
//! exclusive XML canonicalisation: attributes are sorted by their qualified names (namespace
//! declarations first) and namespaces are not resolved, so two literals that bind one prefix
//! to different namespaces compare by spelling, not by what they mean.

use std::sync::Arc;

use super::infinite::InfiniteRange;
use super::reasoner::Datatype;
use super::{DatatypeError, Restricted, Value};
use crate::terms::{DatatypeId, Literal};

pub(super) struct XmlLiteral(pub DatatypeId);

impl Datatype for XmlLiteral {
    fn primitive(&self) -> DatatypeId {
        self.0
    }

    fn value(&self, literal: &Literal) -> Result<Value, DatatypeError> {
        match canonical(&literal.lexical) {
            Some(form) => Ok(Value::Canonical {
                datatype: self.0,
                form: form.into(),
            }),
            None => Err(DatatypeError::InvalidLiteral {
                datatype: self.0,
                lexical: literal.lexical.clone(),
            }),
        }
    }

    fn range(&self) -> Arc<dyn Restricted> {
        InfiniteRange::all(self.0)
    }
}

/// The canonical form of the XML content `xml` (no single root needed), or `None` if it is not
/// well formed.
pub(super) fn canonical(xml: &str) -> Option<String> {
    let mut out = String::with_capacity(xml.len());
    let mut open: Vec<&str> = Vec::new();
    let mut rest = xml;
    while !rest.is_empty() {
        if let Some(r) = rest.strip_prefix("<!--") {
            let end = r.find("-->")?;
            out.push_str("<!--");
            out.push_str(&r[..end]);
            out.push_str("-->");
            rest = &r[end + 3..];
        } else if let Some(r) = rest.strip_prefix("<![CDATA[") {
            let end = r.find("]]>")?;
            escape_text(&r[..end], &mut out);
            rest = &r[end + 3..];
        } else if let Some(r) = rest.strip_prefix("<?") {
            let end = r.find("?>")?;
            out.push_str("<?");
            out.push_str(&r[..end]);
            out.push_str("?>");
            rest = &r[end + 2..];
        } else if let Some(r) = rest.strip_prefix("</") {
            let end = r.find('>')?;
            let name = r[..end].trim_end();
            if open.pop()? != name {
                return None;
            }
            out.push_str("</");
            out.push_str(name);
            out.push('>');
            rest = &r[end + 1..];
        } else if let Some(r) = rest.strip_prefix('<') {
            let (name, empty, after) = start_tag(r, &mut out)?;
            if empty {
                out.push_str("</");
                out.push_str(name);
                out.push('>');
            } else {
                open.push(name);
            }
            rest = after;
        } else {
            let end = rest.find('<').unwrap_or(rest.len());
            escape_text(&decode(&rest[..end])?, &mut out);
            rest = &rest[end..];
        }
    }
    open.is_empty().then_some(out)
}

/// A start tag after its `<`: writes it canonically to `out` and returns the name, whether it
/// was an empty-element tag, and the text after it.
fn start_tag<'a>(r: &'a str, out: &mut String) -> Option<(&'a str, bool, &'a str)> {
    let name_end = r.find(|c: char| c.is_whitespace() || c == '>' || c == '/')?;
    let name = &r[..name_end];
    if name.is_empty() {
        return None;
    }
    let mut rest = r[name_end..].trim_start();
    let mut attributes: Vec<(&str, String)> = Vec::new();
    let empty = loop {
        if let Some(after) = rest.strip_prefix("/>") {
            rest = after;
            break true;
        }
        if let Some(after) = rest.strip_prefix('>') {
            rest = after;
            break false;
        }
        let eq = rest.find('=')?;
        let attribute = rest[..eq].trim_end();
        if attribute.is_empty() || attribute.contains(|c: char| c.is_whitespace() || c == '>') {
            return None;
        }
        let quoted = rest[eq + 1..].trim_start();
        let quote = quoted.chars().next().filter(|c| matches!(c, '"' | '\''))?;
        let end = quoted[1..].find(quote)?;
        let value = decode(&quoted[1..1 + end])?.replace(['\t', '\n', '\r'], " ");
        if attributes.iter().any(|(a, _)| *a == attribute) {
            return None;
        }
        attributes.push((attribute, value));
        rest = quoted[end + 2..].trim_start();
    };
    // Namespace declarations first (the default one, then by prefix), then the others.
    attributes.sort_by_key(|(a, _)| (*a != "xmlns" && !a.starts_with("xmlns:"), *a));
    out.push('<');
    out.push_str(name);
    for (attribute, value) in attributes {
        out.push(' ');
        out.push_str(attribute);
        out.push_str("=\"");
        for c in value.chars() {
            match c {
                '&' => out.push_str("&amp;"),
                '<' => out.push_str("&lt;"),
                '"' => out.push_str("&quot;"),
                '\t' => out.push_str("&#x9;"),
                '\n' => out.push_str("&#xA;"),
                '\r' => out.push_str("&#xD;"),
                c => out.push(c),
            }
        }
        out.push('"');
    }
    out.push('>');
    Some((name, empty, rest))
}

/// `text` with the predefined entities and character references replaced; `None` for a stray `&`.
fn decode(text: &str) -> Option<String> {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(i) = rest.find('&') {
        out.push_str(&rest[..i]);
        let end = rest[i..].find(';')? + i;
        let entity = &rest[i + 1..end];
        match entity {
            "lt" => out.push('<'),
            "gt" => out.push('>'),
            "amp" => out.push('&'),
            "quot" => out.push('"'),
            "apos" => out.push('\''),
            _ => {
                let number = entity.strip_prefix('#')?;
                let code = match number.strip_prefix('x') {
                    Some(hex) => u32::from_str_radix(hex, 16).ok()?,
                    None => number.parse().ok()?,
                };
                out.push(char::from_u32(code)?);
            }
        }
        rest = &rest[end + 1..];
    }
    out.push_str(rest);
    Some(out)
}

fn escape_text(text: &str, out: &mut String) {
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            // A line end is one line feed.
            '\r' if chars.peek() == Some(&'\n') => {}
            '\r' => out.push('\n'),
            c => out.push(c),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::canonical;

    #[test]
    fn tag_spelling_does_not_matter() {
        // WebOnt-miscellaneous-202.
        let a = "<br />\n<img src=\"vn.png\" alt=\"Venn diagram\" longdesc=\"vn.html\" title=\"Venn\"></img>";
        let b = "<br \n></br>\n<img \nsrc=\"vn.png\" title=\n\"Venn\" alt\n=\"Venn diagram\" longdesc=\n\"vn.html\" />";
        assert_eq!(canonical(a), canonical(b));
        assert_eq!(
            canonical(a).unwrap(),
            "<br></br>\n<img alt=\"Venn diagram\" longdesc=\"vn.html\" src=\"vn.png\" title=\"Venn\"></img>"
        );
    }

    #[test]
    fn text_whitespace_counts() {
        // WebOnt-miscellaneous-203.
        assert_ne!(canonical("<a/>\n"), canonical("<a/>"));
        assert_ne!(canonical("\n<a/>"), canonical("<a/>"));
    }

    #[test]
    fn references_and_quotes_are_normalised() {
        assert_eq!(
            canonical("<a b='&#65;&amp;'>&lt;&#x42;</a>"),
            canonical("<a b=\"A&amp;\">&lt;B</a>")
        );
        assert_eq!(canonical("<a>a\r\nb</a>").unwrap(), "<a>a\nb</a>");
    }

    #[test]
    fn ill_formed_content_is_refused() {
        for bad in [
            "<a>",
            "</a>",
            "<a></b>",
            "<a b=c/>",
            "<a b='1' b='2'/>",
            "a & b",
            "<a",
        ] {
            assert_eq!(canonical(bad), None, "{bad}");
        }
    }
}
