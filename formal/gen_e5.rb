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

ROOT = File.expand_path('..', __dir__)
LEAN = Dir[File.join(ROOT, 'formal/Natsuzora/*.lean')].reject { |f| f.include?('/Shared') }.sort
DOC = File.join(ROOT, 'spec/formal.md')
BEGIN_MARK = '<!-- e5:begin (formal/gen_e5.rb が書き出す。手で直さない) -->'
END_MARK = '<!-- e5:end -->'

# [見出し, [[規則, 条項, [Lean の名前...], [テスト "ファイル::名前"...]], ...]]
SECTIONS = [
  ['字句と空白制御', [
    ['テキストは、そのまま出力する', '§4.3', %w[EvalI.text], ['basic::plain text']],
    ['`{[` は、デリミタエスケープ `{[{]}` としてだけテキストに現れる。テキストが 2 つ続かない（最長一致）', '§2.3',
     %w[WFToks encText tokenize_iff], ['delimiter_escape::consecutive escapes']],
    ['タグは最初の `]}` で終わる', '§2.3', %w[NoClose TokOk], ['comment::comment terminates at first close delimiter']],
    ['閉じていないタグは構文エラー', '§6', %w[tokenize_iff], ['errors::unclosed tag open at end of input']],
    ['タグ本体の先頭と末尾の `-` は、空白制御の指定', '§4.3', %w[SplitSpec splitTrim_iff],
     ['whitespace_control::variable trim both']],
    ['コメントは項目にならない', '§4.5.4', %w[isCommentInner leftRev], ['comment::comment is ignored']],
    ['左 trim：直前のテキストの、同じ行の末尾の空白を削る', '§4.3.1', %w[LeftTrimSpec leftRev],
     ['whitespace_control::variable trim before', 'whitespace_control::variable left trim no-op when non-whitespace before tag']],
    ['右 trim：直後のテキストの、空白と改行 1 つを削る', '§4.3.2', %w[RightTrimSpec rightPass],
     ['whitespace_control::variable trim after', 'whitespace_control::variable right trim no-op when non-whitespace on same line']],
    ['右 trim で空になったテキストは出力されず、あとの左 trim は、さらに手前のテキストに効く', '§4.3.3', %w[leftRev],
     ['whitespace_control::left trim skips a text emptied by a right trim']],
    ['左 trim で空になったテキストは出力されたままで、あとの左 trim は、そこで止まる', '§4.3.3', %w[leftRev],
     ['whitespace_control::left trim stops at a text emptied by a left trim']],
    ['実装の `applyTrim` は、独立した仕様 `trimSpec` と一致する', '§4.3', %w[applyTrim_eq_trimSpec],
     ['whitespace_control::if block trim all']]
  ]],
  ['入力の文字コード', [
    ['無効な UTF-8（過長表現、サロゲート、範囲外、途中で切れた列）のテンプレートは、構文エラー', '§2.0',
     %w[ValidUtf8 decodeUtf8_iff renderBytes_invalid], ['invalid_utf8::invalid utf-8: overlong 3 bytes']],
    ['無効かどうかの検査は、字句解析より先に、全体に対して行う', '§2.0 §6', %w[renderBytes_invalid],
     ['invalid_utf8::invalid utf-8: invalid after valid syntax error']],
    ['BOM は、ほかの文字と同じ 1 文字として残す', '§2.0', %w[decodeUtf8_iff], ['invalid_utf8::valid utf-8: BOM is kept as a character']],
    ['有効な UTF-8 なら、どの文字列も、リテラルとして出力できる', '§2.3 §2.0', %w[literal_render renderBytes_literal],
     ['basic::emoji (4-byte UTF-8) in text body']]
  ]],
  ['構文', [
    ['`{[` とタグ種別文字（`#` `/` `!` `%`）の間に、空白は置けない', '§4.3.4', %w[TagGram], ['block_errors::whitespace before hash']],
    ['識別子は `[A-Za-z][A-Za-z0-9_]*`。`_` で始まる識別子は使えない', '§2.1', %w[IsIdent IsAlphaChar],
     ['errors::identifier starting with underscore']],
    ['予約語は識別子にできない', '§2.2', %w[IsIdent reserved_eq], ['errors::reserved word if as variable']],
    ['パスは、識別子を `.` でつないだもの（先頭や連続の `.` は不可）', '§2.1 §4.4', %w[PathGram],
     ['block_errors::double dot in path', 'block_errors::path starting with dot']],
    ['修飾子は `?` か `!` のどちらか 1 つ', '§4.4', %w[ModGram], []],
    ['`if` ブロックは `else` を 1 つまで持てる。`unless` は持てない。`else if` はない', '§4.5.1', %w[Derives],
     ['block_errors::else without if']],
    ['ブロックの開きと閉じが対応する', '§4.5', %w[Derives parse_iff], ['block_errors::if closed with /each']],
    ['`each` は `as 名前` を必ず伴う', '§4.5.2', %w[TagGram], ['block_errors::each without as']]
  ]],
  ['変数展開と文字列化', [
    ['名前解決に失敗すれば、修飾子によらず、そのエラー', '§4.4', %w[EvalI.var_unresolved], ['errors::undefined variable']],
    ['修飾子の表：`null` は `?` なら空、ほかは型エラー。空文字列は `!` なら型エラー', '§4.4', %w[StringifySpec],
     ['stringify::nullable modifier with null', 'errors::required modifier with empty string']],
    ['整数は 10 進で出力する（負なら `-` が付く）', '§3.4', %w[DecInt decInt_toString], ['stringify::stringify min safe integer']],
    ['真偽値、配列、オブジェクトは、文字列化できない（型エラー）', '§3.4', %w[Unprintable], ['errors::stringify array']],
    ['出力は、`& < > " \'` をエスケープする', '§4.4', %w[EscapeList EscapeSpec EvalI.var_ok],
     ['basic::html escaping single quote']],
    ['`unsecure` は、エスケープしないで出力する', '§4.5.3', %w[EvalI.unsecure_ok PlainSpec], ['unsecure::unsecure outputs raw html']],
    ['`unsecure` を使わなければ、データはエスケープされないまま出力に入らない', '§4.4 §4.5.3', %w[xssI_safe provenanceI_safe],
     ['unsecure::escaped and unsecure side by side']]
  ]],
  ['真偽判定と制御構文', [
    ['偽は `false`、`null`、`0`、`""`、`[]`、`{}`。それ以外（`"0"` を含む）は真', '§3.3', %w[TruthySpec],
     ['truthiness::whitespace string is truthy']],
    ['`if`：真なら then、偽なら else（なければ空）', '§4.5.1', %w[EvalI.if_then EvalI.if_else EvalI.if_empty],
     ['if_block::if else - false branch']],
    ['`unless`：偽のときだけ本体を評価する', '§4.5.1', %w[EvalI.unless_skip EvalI.unless_body], ['unless_block::unless zero shows body']],
    ['`each` の対象は配列だけ（それ以外は型エラー）', '§4.5.2', %w[EvalI.each_not_array], ['errors::each on non-array string']],
    ['反復は左から右へ行い、最初のエラーで止まる', '§4.5.2 §6', %w[EvalI.each_cons_head_error EvalI.each_cons_tail_error each_first_error], []],
    ['反復変数は、見えている名前（ルートのキーと外側のスコープ）と重なってはならない', '§5.2', %w[BindsSpec EvalI.each_shadow],
     ['errors::shadowing error in each']]
  ]],
  ['名前解決と入力データ', [
    ['名前は、内側のスコープから外へ、最後にルートの順に探す', '§5.1', %w[LookupIn], ['edge_cases::each then access outer variable']],
    ['パスをたどる：キーがなければ未定義参照、オブジェクトでない値の中は型エラー', '§5.1', %w[WalkSpec],
     ['errors::undefined nested path', 'errors::access property on integer']],
    ['入力データは、ルートが連想配列で、浮動小数点数と範囲外の整数を含まない（参照されない値も対象）', '§3.2', %w[RootOk ValueOk],
     ['errors::fractional float not supported', 'errors::out of range positive integer in if condition']],
    ['`3.0` のような整数とみなせる値は、整数として扱う', '§3.2', %w[ValueOk], ['basic::whole number float treated as integer']]
  ]],
  ['include', [
    ['同じ引数名を 2 回書くと、構文エラー', '§4.6.2.1 `bnf.md` (3)', %w[TagGram ArgsGram],
     ['include::duplicate include arguments are a syntax error']],
    ['`include` の名前は、`/` で始まり、名前セグメントを `/` でつないだもの', '§2.1 §4.5.5', %w[NameGram IsNameSeg],
     ['include::include name cannot end with a slash', 'include::include name must start with a slash']],
    ['名前の各部分は、予約語でもよい。`_` 始まりにはできない', '§2.2 §4.5.5', %w[NameGram IsNameSeg includeName_accepts_reserved],
     ['include::include name segment may be the reserved word true', 'include::include name segment cannot start with underscore']],
    ['引数名には、予約語を使えない', '§2.2', %w[ArgGram IsIdent], ['include::include argument name cannot be a reserved word']],
    ['呼び出し中の名前の `include` は、循環参照（Include エラー）', '§4.6.3', %w[EvalI.include_cycle], ['include::self include is a cycle']],
    ['パーシャルが見つからなければ、Include エラー', '§4.6.1', %w[EvalI.include_missing],
     ['include::include of a missing partial is an include error']],
    ['パーシャルの構文エラーは、その `include` を評価する時点で起きる', '§4.6.2.1 §6', %w[EvalI.include_syntax],
     ['include::syntax error inside partial is a syntax error', 'include::partial syntax error is reported only when evaluated']],
    ['無効な UTF-8 のパーシャルも、同じく、評価する時点の構文エラー', '§2.0 §4.6.2.1', %w[include_invalid_partial],
     ['invalid_utf8::invalid partial is a syntax error', 'invalid_utf8::invalid partial in a branch that is not evaluated is not an error']],
    ['評価の順序：循環、パーシャルの読み込みと構文解析、引数、パーシャルの評価', '§4.6.2.1',
     %w[EvalI.include_cycle EvalI.include_missing EvalI.include_syntax EvalI.include_args_error EvalI.include_ok],
     ['include::missing partial is reported before an undefined argument']],
    ['引数は左から順に評価し、最初のエラーで止まる', '§4.6.2.1', %w[ArgsSpec], ['include::undefined argument value']],
    ['引数だけを束縛した新しいスコープで、パーシャルを評価する。呼び出し元の名前も、読み取りだけはできる', '§4.6.2',
     %w[EvalI.include_ok include_arg_wins include_caller_visible], ['include::partial sees the each variable of the caller']],
    ['ほかの `include` の引数は、パーシャルから見えない', '§4.6.2', %w[EvalI.include_ok],
     ['include::partial cannot see the arguments of another include']],
    ['引数は、同名の変数があってもよい（シャドーイング禁止の例外）', '§5.2', %w[include_arg_wins], ['include::include allows shadowing']],
    ['パーシャルの中の反復変数は、呼び出し元の反復変数や、引数と重なれない', '§5.2', %w[BindsSpec],
     ['include::each variable in a partial cannot shadow an argument', "include::each variable in a partial cannot shadow the caller's each variable"]],
    ['評価されない分岐の `include` は、パーシャルがなくても、エラーにならない', '§4.6.2.1', %w[EvalI.include_ok],
     ['include::partial is loaded only when evaluated']]
  ]],
  ['エラーの順序', [
    ['構文、入力データの検査、評価の順。最初に起きたエラーだけを通知する', '§6', %w[RenderSpecI RenderSpecI.reject RenderSpecI.bad_data],
     ['include::main template syntax error wins over an include error', 'invalid_utf8::invalid utf-8 is reported before the data check']],
    ['節点の列の評価は、先頭の節点のエラーで止まる', '§6', %w[EvalI.nodes_cons_head_error EvalI.nodes_cons_tail_error eval_first_error],
     ['include::an error in the main template before the include wins']],
    ['実装の `render` は、独立した参照仕様と、すべての入力で一致する', '§6', %w[render_iff_I], []]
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

        return [File.basename(file), i + 1] if l.match?(/^\s*\|\s*#{Regexp.escape(sym)}\b/)
      elsif l.match?(/^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|def|inductive|structure|abbrev|class|instance)\s+#{Regexp.escape(sym)}\b/) ||
            l.match?(/^\s*\|\s*#{Regexp.escape(sym)}\b.*:/) && false
        return [File.basename(file), i + 1]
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
    out << '| 確認する規則 | `spec.md` | Lean で読む箇所 | 境界例（共有テスト） |'
    out << '|--------------|-----------|-----------------|----------------------|'
    rows.each do |rule, clause, names, tests|
      refs = names.map do |n|
        file, line = definition_line(n)
        "`#{file}:#{line}` #{n}"
      end
      cell = tests.empty? ? '（共有テストなし）' : tests.map { |t| test_cell(t) }.join('<br>')
      out << "| #{rule} | #{clause} | #{refs.join('<br>')} | #{cell} |"
    end
    out << ''
  end
  out << '#### 対象外' << ''
  OUT_OF_SCOPE.each { |a, b| out << "- #{a}：#{b}。" }
  out.join("\n")
end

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
