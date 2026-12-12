//! Checked templates over random templates: whatever a checked template
//! renders, no character of the data reaches the output unescaped.
//!
//! The data holds all four special characters (`<`, `>`, `"`, `'`), and the
//! templates and partials are made free of them (they are replaced), so the
//! output must be free of them as well. For the templates that were refused,
//! the same data does leak through `unsecure`, which shows the check bites.

use natsuzora::{Partials, Template};
use natsuzora_difftest::noise::noise_case;
use proptest::prelude::*;
use std::fs;

const SPECIALS: &[char] = &['<', '>', '"', '\''];

fn without_specials(text: &str) -> String {
    text.chars().map(|c| if SPECIALS.contains(&c) { 'q' } else { c }).collect()
}

/// The partials of the case in a directory, as the harness lays them out.
fn partials_dir(case: &natsuzora_difftest::TestCase) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    for (name, text) in &case.partials {
        let segments: Vec<&str> = name.split('/').filter(|s| !s.is_empty()).collect();
        let (last, dirs) = segments.split_last().unwrap();
        let mut path = dir.path().to_path_buf();
        for d in dirs {
            path.push(d);
        }
        fs::create_dir_all(&path).unwrap();
        path.push(format!("_{last}.ntzr"));
        fs::write(path, without_specials(text)).unwrap();
    }
    dir
}

fn data() -> serde_json::Value {
    serde_json::json!({
        "x": "<>\"'", "y": ["<", ">", "\"", "'"], "z": {"x": "<>\"'", "n": 0}, "e": "", "n": 5
    })
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 4000, .. ProptestConfig::default() })]

    #[test]
    fn no_character_of_the_data_gets_through(case in noise_case()) {
        let template = without_specials(&case.template);
        let dir = partials_dir(&case);
        let partials = Partials::new(dir.path()).unwrap();
        if let Ok(checked) = Template::parse_checked(&template) {
            let page = checked.with_partials(&partials);
            if let Ok(out) = page.render(&data()) {
                prop_assert!(
                    !out.contains(SPECIALS),
                    "a special character got through: {out:?}\ntemplate: {template:?}"
                );
            }
        }
    }
}

/// Without the check the same data does get through, so the property above is
/// not true for want of anything to leak.
#[test]
fn unsecure_leaks_and_the_check_refuses_it() {
    let dir = tempfile::tempdir().unwrap();
    let partials = Partials::new(dir.path()).unwrap();
    let source = "{[!unsecure x ]}";
    let leaked = Template::parse(source).unwrap().with_partials(&partials).render(&data()).unwrap();
    assert!(leaked.contains(SPECIALS));
    assert!(Template::parse_checked(source).is_err());
}

/// The noise includes checked templates that render the data (escaped), and
/// templates that are refused, in numbers.
#[test]
fn the_noise_reaches_both_sides_of_the_check() {
    use proptest::strategy::{Strategy, ValueTree};
    use proptest::test_runner::TestRunner;
    let mut runner = TestRunner::deterministic();
    let strategy = noise_case();
    let (mut refused, mut rendered_data, mut accepted) = (0, 0, 0);
    for _ in 0..4000 {
        let case = strategy.new_tree(&mut runner).unwrap().current();
        let template = without_specials(&case.template);
        let dir = partials_dir(&case);
        let partials = Partials::new(dir.path()).unwrap();
        match Template::parse_checked(&template) {
            Err(_) => refused += usize::from(template.contains("unsecure")),
            Ok(checked) => {
                accepted += 1;
                if let Ok(out) = checked.with_partials(&partials).render(&data()) {
                    rendered_data += usize::from(out.contains("&lt;&gt;&quot;&#39;"));
                }
            }
        }
    }
    eprintln!("accepted {accepted}, refused for unsecure {refused}, rendered the data escaped {rendered_data}");
    assert!(refused >= 50 && rendered_data >= 100, "{refused} {rendered_data}");
}
