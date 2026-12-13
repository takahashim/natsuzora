# Natsuzora Spec Tests

共通テストケースによる Natsuzora 実装の互換性検証。

## テストケースフォーマット

### 成功ケース

```json
{
  "name": "テスト名",
  "template": "テンプレート文字列",
  "data": { "key": "value" },
  "expected": "期待される出力"
}
```

### エラーケース

```json
{
  "name": "テスト名",
  "template": "テンプレート文字列",
  "data": { "key": "value" },
  "error": "エラータイプ"
}
```

エラータイプ:
- `UndefinedVariable` - 未定義変数
- `TypeError` - 型エラー（stringify不可、each対象が配列でない等）
- `ReservedWordError` - 予約語を変数名として使用
- `ParseError` - 構文エラー
- `ShadowingError` - シャドーイング違反
- `ContextError` - 出力の文脈（spec.md 4.7）が許さない位置での変数展開

### バイト列のケース（無効な UTF-8）

JSON の文字列は、無効な UTF-8 を持てないので、バイト列を16進の文字列（小文字、2桁ずつ）で書く。
`template_hex` は `template` の代わり、`partials_hex` は `partials` の代わりに使う（値がパーシャルのバイト列）。
通常のケースと同じく、`expected` か `error` を持つ。

```json
{
  "name": "テスト名",
  "template_hex": "7b5b2078205d7dff",
  "data": { "x": "a" },
  "error": "SyntaxError"
}
```

### インクルードケース

```json
{
  "name": "テスト名",
  "template": "テンプレート文字列",
  "partials": {
    "/path/name": "パーシャル内容"
  },
  "data": { "key": "value" },
  "expected": "期待される出力"
}
```

### 方針を指定するケース

`policy` があれば、既定の方針（spec.md 4.7.7）を変えて描画する。キーは方針の項目、値は、既定の項目から除く名前
（`remove`）と、足す名前（`add`）。除いてから足す。名前は小文字にして比べる。`policy` がなければ、既定の方針。

| キー | 方針の項目 |
|------|-----------|
| `forbidden_attrs` | 禁止する属性 |
| `forbidden_prefixes` | 禁止する属性の接頭辞 |
| `forbidden_element_attrs` | 禁止する要素の属性（`["script", "src"]` のような、要素名と属性名の組） |
| `css_attrs` | CSS の値の属性 |
| `url_attrs` | URL の属性 |
| `url_parts` | URL と推測する、属性名の一部 |
| `schemes` | 許すスキーム |

```json
{
  "name": "テスト名",
  "template": "<p style=\"{[ c ]}\">",
  "data": { "c": "color: red" },
  "policy": { "css_attrs": { "remove": ["style"] } },
  "expected": "<p style=\"color: red\">"
}
```

## テストファイル

| ファイル | 内容 |
|----------|------|
| `basic.json` | 基本的な変数展開、HTMLエスケープ |
| `if_block.json` | 条件分岐（if/else） |
| `each_block.json` | ループ（each）|
| `unsecure.json` | エスケープ無効化 |
| `truthiness.json` | 真偽判定 |
| `stringify.json` | 文字列化 |
| `errors.json` | エラーケース |
| `include.json` | インクルード |
| `context.json` | 出力の文脈（spec.md 4.7）と方針 |

## 実装での使用例

### Ruby

```ruby
require 'json'
require 'natsuzora'

tests = JSON.parse(File.read('basic.json'))
tests['tests'].each do |test|
  result = Natsuzora.render(test['template'], test['data'])
  if test['expected']
    raise "#{test['name']} failed" unless result == test['expected']
  end
rescue => e
  if test['error']
    # エラーが期待される場合は成功
  else
    raise
  end
end
```

### Rust

```rust
use serde_json::{json, Value};
use std::fs;

#[derive(Deserialize)]
struct TestCase {
    name: String,
    template: String,
    data: Value,
    expected: Option<String>,
    error: Option<String>,
}

#[derive(Deserialize)]
struct TestFile {
    tests: Vec<TestCase>,
}

fn run_tests(file: &str) {
    let content = fs::read_to_string(file).unwrap();
    let test_file: TestFile = serde_json::from_str(&content).unwrap();

    for test in test_file.tests {
        let result = natsuzora::render(&test.template, test.data.clone());

        match (result, test.expected, test.error) {
            (Ok(output), Some(expected), None) => {
                assert_eq!(output, expected, "Test '{}' failed", test.name);
            }
            (Err(_), None, Some(_)) => {
                // Expected error occurred
            }
            _ => panic!("Unexpected result for '{}'", test.name),
        }
    }
}
```
