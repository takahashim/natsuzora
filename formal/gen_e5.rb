#!/usr/bin/env ruby
# frozen_string_literal: true

# spec/formal.md の E5 対応表（規則 1 つにつき 1 行）を書き出す。
#
# 各行は、規則、`spec.md` の条項、Lean の定義かコンストラクタ、境界を示す共有テストを持つ。
# Lean の名前と共有テストの名前は、存在を確かめ、行番号を求めて書き込む。存在しなければ失敗する。
#
# 使い方:
#   ruby gen_e5.rb          # spec/formal.md の表を書き換える
#   ruby gen_e5.rb --check  # 表が最新か確かめる（CI）

require 'json'
require 'set'

ROOT = File.expand_path('..', __dir__)
LEAN = Dir[File.join(ROOT, 'formal/Natsuzora/*.lean'), File.join(ROOT, 'formal/Natsuzora/Spec/*.lean')].reject { |f| f.include?('/Shared') }.sort
DOC = File.join(ROOT, 'spec/formal.md')
BEGIN_MARK = '<!-- e5:begin (formal/gen_e5.rb が書き出す。手で直さない) -->'
END_MARK = '<!-- e5:end -->'

# [見出し, [[規則 ID, 規則, 条項, [Lean の名前...], [テスト "ファイル::名前"...]], ...]]
SECTIONS = [
  ['字句と空白制御', [
    ['lex.text-verbatim', 'テキストは、そのまま出力する', '§4.3', %w[Eval.text], ['basic::plain text']],
    ['lex.delimiter-escape', '`{[` は、デリミタエスケープ `{[{]}` としてだけテキストに現れる。テキストが 2 つ続かない（最長一致）', '§2.3',
     %w[WFToksF encText tokenize_iff WFToks TokOk unlex unlexTok tagBody], ['delimiter_escape::consecutive escapes']],
    ['lex.tag-end', 'タグは最初の `]}` で終わる', '§2.3', %w[NoClose TokOkF], ['comment::comment terminates at first close delimiter']],
    ['lex.unclosed-tag', '閉じていないタグは構文エラー', '§6', %w[tokenize_iff], ['errors::unclosed tag open at end of input']],
    ['trim.dash-flag', 'タグ本体の先頭と末尾の `-` は、空白制御の指定', '§4.3', %w[SplitSpec splitTrim_iff DashLeft DashRight],
     ['whitespace_control::variable trim both']],
    ['lex.comment-skipped', 'コメントは項目にならない', '§4.5.4', %w[isCommentInner leftRev IsCommentTag], ['comment::comment is ignored']],
    ['trim.left', '左 trim：直前のテキストの、同じ行の末尾の空白を削る', '§4.3.1', %w[LeftTrimSpec leftRev],
     ['whitespace_control::variable trim before', 'whitespace_control::variable left trim no-op when non-whitespace before tag']],
    ['trim.right', '右 trim：直後のテキストの、空白と改行 1 つを削る', '§4.3.2', %w[RightTrimSpec rightPass],
     ['whitespace_control::variable trim after', 'whitespace_control::variable right trim no-op when non-whitespace on same line']],
    ['trim.right-empty', '右 trim で空になったテキストは出力されず、あとの左 trim は、さらに手前のテキストに効く', '§4.3.3', %w[leftRev],
     ['whitespace_control::left trim skips a text emptied by a right trim']],
    ['trim.left-empty', '左 trim で空になったテキストは出力されたままで、あとの左 trim は、そこで止まる', '§4.3.3', %w[leftRev],
     ['whitespace_control::left trim stops at a text emptied by a left trim']],
    ['trim.impl-eq-spec', '実装の `applyTrim` は、独立した仕様 `trimSpec` と一致する', '§4.3', %w[applyTrim_eq_trimSpec TrimRel RightScan LeftScan trimRel_iff],
     ['whitespace_control::if block trim all']]
  ]],
  ['入力の文字コード', [
    ['utf8.invalid', '無効な UTF-8（過長表現、サロゲート、範囲外、途中で切れた列）のテンプレートは、構文エラー', '§2.0',
     %w[ValidUtf8 decodeUtf8_iff renderBytes_invalid encodeScalar encodeChars], ['invalid_utf8::invalid utf-8: overlong 3 bytes']],
    ['utf8.check-first', '無効かどうかの検査は、字句解析より先に、全体に対して行う', '§2.0 §6', %w[renderBytes_invalid],
     ['invalid_utf8::invalid utf-8: invalid after valid syntax error']],
    ['utf8.bom', 'BOM は、ほかの文字と同じ 1 文字として残す', '§2.0', %w[decodeUtf8_iff], ['invalid_utf8::valid utf-8: BOM is kept as a character']],
    ['utf8.literal-any-text', '有効な UTF-8 なら、どの文字列も、リテラルとして出力できる', '§2.3 §2.0', %w[literal_render renderBytes_literal],
     ['basic::emoji (4-byte UTF-8) in text body']]
  ]],
  ['構文', [
    ['syntax.no-space-after-open', '`{[` とタグ種別文字（`#` `/` `!` `%`）の間に、空白は置けない', '§4.3.4', %w[TagGram IsWsOpt IsWsPlus], ['block_errors::whitespace before hash']],
    ['syntax.ident', '識別子は `[A-Za-z][A-Za-z0-9_]*`。`_` で始まる識別子は使えない', '§2.1', %w[IsIdent IsAlphaChar],
     ['errors::identifier starting with underscore']],
    ['syntax.reserved', '予約語は識別子にできない', '§2.2', %w[IsIdent reserved_eq], ['errors::reserved word if as variable']],
    ['syntax.path', 'パスは、識別子を `.` でつないだもの（先頭や連続の `.` は不可）', '§2.1 §4.4', %w[PathGram],
     ['block_errors::double dot in path', 'block_errors::path starting with dot']],
    ['syntax.modifier', '修飾子は `?` か `!` のどちらか 1 つ', '§4.4', %w[ModGram], []],
    ['syntax.if-else', '`if` ブロックは `else` を 1 つまで持てる。`unless` は持てない。`else if` はない', '§4.5.1', %w[Derives],
     ['block_errors::else without if']],
    ['syntax.block-match', 'ブロックの開きと閉じが対応する', '§4.5', %w[Derives parse_iff], ['block_errors::if closed with /each']],
    ['syntax.each-as', '`each` は `as 名前` を必ず伴う', '§4.5.2', %w[TagGram], ['block_errors::each without as']]
  ]],
  ['変数展開と文字列化', [
    ['var.unresolved', '名前解決に失敗すれば、修飾子によらず、そのエラー', '§4.4', %w[Eval.var_unresolved ResolveSpec], ['errors::undefined variable']],
    ['var.modifier-table', '修飾子の表：`null` は `?` なら空、ほかは型エラー。空文字列は `!` なら型エラー', '§4.4', %w[StringifySpec],
     ['stringify::nullable modifier with null', 'errors::required modifier with empty string']],
    ['stringify.integer', '整数は 10 進で出力する（負なら `-` が付く）', '§3.4', %w[DecInt decInt_toString DecNat], ['stringify::stringify min safe integer']],
    ['stringify.unprintable', '真偽値、配列、オブジェクトは、文字列化できない（型エラー）', '§3.4', %w[Unprintable Eval.var_stringify_error], ['errors::stringify array']],
    ['escape.html', '出力は、`& < > " \'` をエスケープする', '§4.4', %w[EscapeList EscapeSpec Eval.var_ok],
     ['basic::html escaping single quote']],
    ['unsecure.raw', '`unsecure` は、エスケープしないで出力する', '§4.5.3', %w[Eval.unsecure_ok PlainSpec Eval.unsecure_unresolved Eval.unsecure_stringify_error], ['unsecure::unsecure outputs raw html']],
    ['unsecure.no-raw-data', '`unsecure` を使わなければ、データはエスケープされないまま出力に入らない', '§4.4 §4.5.3', %w[xssI_safe provenanceI_safe],
     ['unsecure::escaped and unsecure side by side']]
  ]],
  ['出力の文脈', [
    ['context.track', '出力の文脈は、評価の前に、テンプレートのテキストだけを読んで決める。変数展開は文脈を変えない（URL の値の先頭を除く）', '§4.7.1',
     %w[Html analyzeNodes analyzeNode afterNode Eval.nodes_cons_ok], ['context::after the tag ends', 'context::after a comment']],
    ['context.branch', '`if` と `unless` は、各節の終わりの状態を合わせる', '§4.7.1', %w[analyzeNode],
     ['context::optional attribute', 'context::branches in different places', 'context::unless body opens a tag']],
    ['context.each', '`each` の本体は、前の状態と合わせた状態 S1 から読み、S1 に戻らなければならない', '§4.7.1', %w[eachEntry Eval.each_items],
     ['context::each body in text', 'context::each body not run', 'context::each in a url']],
    ['context.static', '文脈の誤りは、評価されない分岐でも、入力データの検査より先に、文脈エラー', '§4.7.1', %w[render_context_before_data],
     ['context::error in a branch not taken', 'context::context before data']],
    ['context.states', '状態の遷移（HTML の字句解析の簡略版）', '§4.7.2', %w[Quote TagPos htmlStep htmlFeed tagStep betweenStep commentStep isHtmlWs lowerAscii lowerName],
     ['context::bogus comment', 'context::doctype then text', 'context::less-than in text is not a tag']],
    ['context.raw-text', '`script` などの要素の中身は、終了タグまで生テキスト。`noscript` は生テキストにしない', '§4.7.2', %w[rawTags closeTag rawStep],
     ['context::after the script ends', 'context::script content with upper-case tag',
      'context::noscript is not raw text: unquoted attribute']],
    ['context.join', '2 つの状態は、同じなら合わせられ、同じ URL の値の中なら、データのあとに合わせる', '§4.7.3', %w[joinHtml],
     ['context::branch inside a url', 'context::branch inside a url, both at the head']],
    ['context.url-prefix', 'URL の値の先頭は、テンプレートのテキストの接頭辞を持ち、スキームが決まると確定する', '§4.7.4', %w[UrlPos urlStep isUrlTerm isTabOrNewline varNext kindTracks],
     ['context::scheme after the data', 'context::character reference before the data', 'context::url after a fixed prefix']],
    ['context.url', '値の先頭に置いた変数展開は、許すスキームか相対 URL でなければ、文脈エラー', '§4.7.4', %w[urlOk schemeOk isUrlStop],
     ['context::javascript url', 'context::javascript url with a tab', 'context::relative url with a colon', 'context::scheme prefix in the template']],
    ['context.var', '変数展開は、テキスト、不正なコメント、生テキスト（`script`、`style` を除く）、引用符で囲んだ属性値でだけ書ける', '§4.7.5',
     %w[varPos varAllowed varOk Eval.var_ok Eval.var_context], ['context::text content', 'context::html comment', 'context::script element content', 'context::event handler']],
    ['context.css', '`style` 属性の値の中の変数展開は、英数字、空白、`#` `%` `.` `,` `-` `_` 以外を含めば、文脈エラー', '§4.7.5', %w[cssOk cssChar],
     ['context::css value', 'context::css declaration', 'context::css function', 'context::css colon']],
    ['context.in-tag', 'タグの中の、引用符で囲んだ値の外には、変数展開を書けない', '§4.7.5', %w[varPos],
     ['context::unquoted attribute value', 'context::inside a tag', 'context::tag name']],
    ['context.unsecure', '`unsecure` は、テキストの状態でだけ書け、出力は検査しない', '§4.7.6', %w[Eval.unsecure_ok], ['context::unsecure in text', 'context::unsecure in an attribute']],
    ['context.include', '`include` は、テキストの状態でだけ書け、パーシャルはテキストの状態で始まり、テキストの状態で終わる', '§4.7.6', %w[partialOk Eval.include_context],
     ['context::include in text', 'context::include in an attribute', 'context::partial that ends in a tag']],
    ['context.attr-kind', '属性は、固定の規則で、JS、URL、`style`、普通に分ける', '§4.7.7', %w[AttrKind attrKind jsAttr urlAttr compareName hasInfix quoteChar],
     ['context::event handler, data- prefix', 'context::data attribute as url', 'context::custom url attribute', 'context::xlink href']],
    ['context.policy', '描画の API で、変数展開を書けない属性（名前と接頭辞）を足せる。分類は変えない', '§4.7.7', %w[Policy defaultPolicy extraForbidden inNames],
     ['context::forbid: framework prefix', 'context::forbid: a url attribute keeps the rules for its text', 'context::forbid: names are case-insensitive']],
    ['context.allow-data', '`data-` で始まる属性は、名前を挙げれば JS の属性として扱わず、残りの規則で分類する。`data-` で始まらない名前は効かず、禁止が優先する', '§4.7.7', %w[dataAllowed attrKind jsBlocked varAllowed],
     ['context::allow: data-to named', 'context::allow: only the named attribute', 'context::allow: onclick cannot be named', 'context::allow: a forbidden attribute stays forbidden',
      'context::allow: a named data- attribute that is also a URL attribute keeps the URL rules']]
  ]],
  ['真偽判定と制御構文', [
    ['truthy.table', '偽は `false`、`null`、`0`、`""`、`[]`、`{}`。それ以外（`"0"` を含む）は真', '§3.3', %w[TruthySpec],
     ['truthiness::whitespace string is truthy']],
    ['if.branch', '`if`：真なら then、偽なら else（なければ空）', '§4.5.1', %w[Eval.if_then Eval.if_else Eval.if_empty Eval.if_unresolved],
     ['if_block::if else - false branch']],
    ['unless.body', '`unless`：偽のときだけ本体を評価する', '§4.5.1', %w[Eval.unless_skip Eval.unless_body Eval.unless_unresolved], ['unless_block::unless zero shows body']],
    ['each.array-only', '`each` の対象は配列だけ（それ以外は型エラー）', '§4.5.2', %w[Eval.each_not_array Eval.each_unresolved Eval.each_items], ['errors::each on non-array string']],
    ['each.order', '反復は左から右へ行い、最初のエラーで止まる', '§4.5.2 §6', %w[Eval.each_cons_head_error Eval.each_cons_tail_error each_first_error Eval.each_nil Eval.each_cons_ok], []],
    ['each.shadowing', '反復変数は、見えている名前（ルートのキーと外側のスコープ）と重なってはならない', '§5.2', %w[BindsSpec Eval.each_shadow],
     ['errors::shadowing error in each']]
  ]],
  ['名前解決と入力データ', [
    ['scope.lookup-order', '名前は、内側のスコープから外へ、最後にルートの順に探す', '§5.1', %w[LookupIn Find LookupSpec], ['edge_cases::each then access outer variable']],
    ['scope.walk', 'パスをたどる：キーがなければ未定義参照、オブジェクトでない値の中は型エラー', '§5.1', %w[WalkSpec],
     ['errors::undefined nested path', 'errors::access property on integer']],
    ['data.root-valid', '入力データは、ルートが連想配列で、浮動小数点数と範囲外の整数を含まない（参照されない値も対象）', '§3.2', %w[RootOk ValueOk],
     ['errors::fractional float not supported', 'errors::out of range positive integer in if condition']],
    ['data.types', 'Integer、String、Boolean、Null、Array、Map の 6 種類。整数は ±(2^53−1) の範囲', '§3.1', %w[ValueOk], ['errors::out of range positive integer in if condition']],
    ['data.whole-float', '`3.0` のような整数とみなせる値は、整数として扱う', '§3.2', %w[ValueOk], ['basic::whole number float treated as integer']]
  ]],
  ['include', [
    ['include.dup-args', '同じ引数名を 2 回書くと、構文エラー', '§4.6.2.1 `bnf.md` (3)', %w[TagGram ArgsGram],
     ['include::duplicate include arguments are a syntax error']],
    ['include.name', '`include` の名前は、`/` で始まり、名前セグメントを `/` でつないだもの', '§2.1 §4.5.5', %w[NameGram IsNameSeg],
     ['include::include name cannot end with a slash', 'include::include name must start with a slash']],
    ['include.name-segment', '名前の各部分は、予約語でもよい。`_` 始まりにはできない', '§2.2 §4.5.5', %w[NameGram IsNameSeg includeName_accepts_reserved],
     ['include::include name segment may be the reserved word true', 'include::include name segment cannot start with underscore']],
    ['include.arg-name', '引数名には、予約語を使えない', '§2.2', %w[ArgGram IsIdent], ['include::include argument name cannot be a reserved word']],
    ['include.cycle', '呼び出し中の名前の `include` は、循環参照（Include エラー）', '§4.6.3', %w[Eval.include_cycle], ['include::self include is a cycle']],
    ['include.missing', 'パーシャルが見つからなければ、Include エラー', '§4.6.1', %w[Eval.include_missing],
     ['include::include of a missing partial is an include error']],
    ['include.syntax-at-eval', 'パーシャルの構文エラーは、その `include` を評価する時点で起きる', '§4.6.2.1 §6', %w[Eval.include_syntax],
     ['include::syntax error inside partial is a syntax error', 'include::partial syntax error is reported only when evaluated']],
    ['include.invalid-utf8-partial', '無効な UTF-8 のパーシャルも、同じく、評価する時点の構文エラー', '§2.0 §4.6.2.1', %w[include_invalid_partial RenderBytesSpec PartialSource PartialsSource],
     ['invalid_utf8::invalid partial is a syntax error', 'invalid_utf8::invalid partial in a branch that is not evaluated is not an error']],
    ['include.eval-order', '評価の順序：循環、パーシャルの読み込みと構文解析、引数、パーシャルの評価', '§4.6.2.1',
     %w[Eval.include_cycle Eval.include_missing Eval.include_syntax Eval.include_args_error Eval.include_ok],
     ['include::missing partial is reported before an undefined argument']],
    ['include.args-order', '引数は左から順に評価し、最初のエラーで止まる', '§4.6.2.1', %w[ArgsSpec], ['include::undefined argument value']],
    ['include.scope', '引数だけを束縛した新しいスコープで、パーシャルを評価する。呼び出し元の名前も、読み取りだけはできる', '§4.6.2',
     %w[Eval.include_ok include_arg_wins include_caller_visible], ['include::partial sees the each variable of the caller']],
    ['include.args-private', 'ほかの `include` の引数は、パーシャルから見えない', '§4.6.2', %w[Eval.include_ok],
     ['include::partial cannot see the arguments of another include']],
    ['include.arg-shadow', '引数は、同名の変数があってもよい（シャドーイング禁止の例外）', '§5.2', %w[include_arg_wins], ['include::include allows shadowing']],
    ['include.each-shadow', 'パーシャルの中の反復変数は、呼び出し元の反復変数や、引数と重なれない', '§5.2', %w[BindsSpec],
     ['include::each variable in a partial cannot shadow an argument', "include::each variable in a partial cannot shadow the caller's each variable"]],
    ['include.lazy', '評価されない分岐の `include` は、パーシャルがなくても、エラーにならない', '§4.6.2.1', %w[Eval.include_ok],
     ['include::partial is loaded only when evaluated']]
  ]],
  ['文法（`bnf.md`）', [
    ['meta.bnf-grammar', '`bnf.md` の文法ブロックは、Lean の値 `rules` から `gen_bnf.rb` が書き出す。値の意味は `Matches`。実装の構文判定との照合は `check_bnf.rb`（全列挙）', '`bnf.md`', %w[Ex Rule rules constraints lookup words Matches BnfAccepts BnfValid ArgsDistinct IncludeShape bnf_of_loads bnf_forward bnf_iff_shape loads_of_bnf loads_argsDistinct bnf_valid_iff], []]
  ]],
  ['エラーの順序', [
    ['error.order', '構文、入力データの検査、評価の順。最初に起きたエラーだけを通知する', '§6', %w[RenderSpec RenderSpec.reject RenderSpec.bad_data],
     ['include::main template syntax error wins over an include error', 'invalid_utf8::invalid utf-8 is reported before the data check']],
    ['error.node-order', '節点の列の評価は、先頭の節点のエラーで止まる', '§6', %w[Eval.nodes_cons_head_error Eval.nodes_cons_tail_error eval_first_error Eval.nodes_nil Eval.nodes_cons_ok],
     ['include::an error in the main template before the include wins']],
    ['meta.render-eq-spec', '実装の `render` は、独立した参照仕様と、すべての入力で一致する', '§6', %w[render_iff_I Judge Loads toOutcome], []]
  ]]
].freeze

OUT_OF_SCOPE = [
  ['§4.6.1 ファイル解決、§4.6.4 セキュリティ（パストラバーサル）',
   'ファイルシステムに関わるので、Lean の対象外。Rust と Ruby の共有テストと、difftest が確かめる']
].freeze

def definition_line(name)
  owner, sym = name.include?('.') ? name.split('.', 2) : [nil, name]
  LEAN.each do |file|
    lines = File.readlines(file)
    in_owner = owner.nil?
    lines.each_with_index do |l, i|
      if owner
        in_owner = l.match?(/^(?:inductive|structure)\s+#{Regexp.escape(owner)}\b/) if l.match?(/^(?:inductive|structure|def|theorem|abbrev|mutual|end)\b/)
        next unless in_owner

        return [file.sub(%r{.*/Natsuzora/}, ''), i + 1] if l.match?(/^\s*\|\s*#{Regexp.escape(sym)}\b/)
      elsif l.match?(/^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|def|inductive|structure|abbrev|class|instance)\s+#{Regexp.escape(sym)}\b/) ||
            l.match?(/^\s*\|\s*#{Regexp.escape(sym)}\b.*:/) && false
        return [file.sub(%r{.*/Natsuzora/}, ''), i + 1]
      end
    end
  end
  raise "Lean の定義が見つからない: #{name}"
end

def shared_tests
  @shared_tests ||= Dir[File.join(ROOT, 'tests/*.json')].to_h do |f|
    data = JSON.parse(File.read(f))
    tests = data.is_a?(Hash) ? data['tests'] : data
    [File.basename(f, '.json'), tests.map { |t| t['name'] }]
  end
end

def test_cell(ref)
  file, name = ref.split('::', 2)
  raise "共有テストが見つからない: #{ref}" unless shared_tests.fetch(file) { raise "ファイルがない: #{file}" }.include?(name)

  "#{file}.json「#{name}」"
end

def render_table
  out = []
  SECTIONS.each do |title, rows|
    out << "#### #{title}" << ''
    out << '| ID | 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |'
    out << '|----|--------------|-----------|-----------------|----------------------|'
    rows.each do |id, rule, clause, names, tests|
      refs = names.map do |n|
        file, line = definition_line(n)
        "`#{file}:#{line}` #{n}"
      end
      cell = tests.empty? ? '（共有テストなし）' : tests.map { |t| test_cell(t) }.join('<br>')
      out << "| `#{id}` | #{rule} | #{clause} | #{refs.join('<br>')} | #{cell} |"
    end
    out << ''
  end
  out << '#### 対象外' << ''
  OUT_OF_SCOPE.each { |a, b| out << "- #{a}：#{b}。" }
  out.join("\n")
end

# --- 規則 ID の検査（spec/formal.md の「規則 ID」） ---------------------------------------------------
# - `spec.md` と `bnf.md` の `<!-- rule: ID -->` と、表の規則 ID が、過不足なく対応する
# - `Spec/` のすべての定義（型と文字の分類を除く）が、どれかの規則の行に現れる。`Eval` は、構成子ごとに現れる
META_IDS = %w[trim.impl-eq-spec meta.render-eq-spec meta.bnf-grammar].freeze # 仕様の文ではなく、実装と仕様の一致の定理
AUX_DECLS = %w[Tok.isText RTok t r s a eraseUrl bStep bFeed isSchemeChar urlNorm schemeScan browserScheme].freeze # 他の定義の補助（トークンの判定、走査の途中結果の型）と、データの位置の安全性（`render_data_positions`）の主張のための、出力を読む字句解析と、ブラウザが取り出す URL のスキーム

# `spec.md` §2〜§6 の箇条書き、表、段落（正例・誤例、注、設計意図、§4.1 の例の表を除く）は、導入の行か、その群の
# どれかの行に、印を持つ。印は、規則 ID（`<!-- rule: ID -->`）か、範囲の印（`<!-- scope: intro -->` 見出しの導入、
# `<!-- scope: cont -->` 直前の規則の続き、`<!-- scope: out -->` Lean の対象外で `spec.md` が規範）のどれか。
MARK = /<!-- (rule|scope): /

def unmarked_groups
  fence = false
  skip = false
  cur = nil
  para = nil
  prev_marked = false
  groups = []
  File.readlines(File.join(ROOT, 'spec/spec.md')).each_with_index do |l, i|
    if l.start_with?('```') then fence = !fence
    elsif fence then next
    elsif (m = l.match(/^(#+) (.*)/))
      skip = m[1].size <= 1 || m[2].match?(/\A(0\.|1\.|4\.1)|設計意図|正例|\A例|\A注|手順|概要/)
      cur = para = nil
      prev_marked = false
    elsif l.strip.empty? then cur = para = nil
    elsif l.match?(/\A(- |\d+\. |\| )/) && !l.match?(/\A\|[-| ]+\|\s*$/)
      para = nil
      next if skip

      if cur.nil?
        cur = { line: i + 1, marked: prev_marked, text: l.strip[0, 40] }
        groups << cur
      end
      cur[:marked] ||= l.match?(MARK)
    elsif l.start_with?('<!-- bnf:') || l.match?(/\A\s+- /) || l.match?(/\A\s*\(例/) || l.include?('機械が読める例') || l.match?(/\A\|[-| ]+\|\s*$/)
      next
    else
      cur = nil
      marked = l.match?(MARK)
      prev_marked = marked
      next if skip

      if para.nil?
        para = { line: i + 1, marked: marked, text: l.strip[0, 40] }
        groups << para
      else para[:marked] ||= marked
      end
    end
  end
  groups.reject { |g| g[:marked] }
end

def check_rules
  errors = []
  unmarked_groups.each { |g| errors << "spec.md:#{g[:line]} の箇条書き、表、段落に、規則か範囲の印がない: #{g[:text]}" }
  rows = SECTIONS.flat_map { |_, r| r }
  ids = rows.map(&:first)
  errors << "規則 ID が重複している: #{ids.tally.select { |_, n| n > 1 }.keys}" if ids.uniq.size != ids.size
  marked = %w[spec bnf].flat_map { |f| File.read(File.join(ROOT, "spec/#{f}.md")).scan(/<!-- rule: ([\w.-]+) -->/).flatten }
  errors << "同じ ID の印が 2 か所にある: #{marked.tally.select { |_, n| n > 1 }.keys}" if marked.uniq.size != marked.size
  (ids - META_IDS - marked).each { |i| errors << "spec.md、bnf.md に印がない規則 ID: #{i}" }
  (marked - ids).each { |i| errors << "表にない規則 ID の印: #{i}" }
  META_IDS.each { |i| errors << "メタの ID は表にある必要がある: #{i}" unless ids.include?(i) }

  names = rows.flat_map { |r| r[3] }.to_set
  decls = {}
  ctors = {}
  Dir[File.join(ROOT, 'formal/Natsuzora/Spec/*.lean')].reject { |f| File.basename(f).start_with?('Contract') }.sort.each do |f|
    owner = nil
    File.foreach(f) do |l|
      if (m = l.match(/^(?:inductive|structure|def|abbrev)\s+([\w.]+)/))
        decls[m[1]] = File.basename(f)
        owner = l.start_with?('inductive') ? m[1] : nil
      elsif owner && (m = l.match(/^  \| (\w+)/))
        (ctors[owner] ||= []) << m[1]
      end
    end
  end
  decls.each do |d, f|
    next if %w[Types.lean Chars.lean].include?(f) || AUX_DECLS.include?(d)

    covered = names.include?(d) || ctors.fetch(d, []).any? { |c| names.include?("#{d}.#{c}") }
    errors << "Spec/#{f} の #{d} が、どの規則の行にも現れない" unless covered
  end
  ctors.fetch('Eval').each { |c| errors << "Eval.#{c} が、どの規則の行にも現れない" unless names.include?("Eval.#{c}") }
  return if errors.empty?

  warn errors
  exit 1
end

check_rules

table = "#{BEGIN_MARK}\n\n#{render_table}\n\n#{END_MARK}"
doc = File.read(DOC)
raise "#{DOC} に #{BEGIN_MARK} と #{END_MARK} がない" unless doc.include?(BEGIN_MARK) && doc.include?(END_MARK)

updated = doc.sub(/#{Regexp.escape(BEGIN_MARK)}.*?#{Regexp.escape(END_MARK)}/m) { table }
if ARGV.include?('--check')
  if updated == doc
    puts 'E5 table is up to date'
  else
    warn 'E5 table is stale: run `ruby formal/gen_e5.rb`'
    exit 1
  end
else
  File.write(DOC, updated)
  puts "wrote E5 table (#{SECTIONS.sum { |_, r| r.size }} rules)"
end
