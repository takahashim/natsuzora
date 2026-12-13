#!/usr/bin/env ruby
# frozen_string_literal: true

# 例を生成する：golden.json の事例から、Natsuzora/RenderGolden.lean を書き出す。
#
# `render` を Lean に一度に計算させると重いので、各例を字句と構文、データの検査、評価の 3 段に
# 分けて示す（`RenderExamples.lean`）。そのために、節点の列を値として例に書き込む。節点の列は、
# コンパイル済みの実行ファイル `front` が、`frontEnd` の結果として出力する。
#
# 使い方:
#   cd formal && ./check.sh                 # front をビルドしておく
#   ruby gen_golden.rb                      # RenderGolden.lean を書き出す
#   ruby gen_golden.rb --shared             # 共有テスト ../tests/*.json の全件を Natsuzora/Shared/ に書き出す
#   ruby gen_golden.rb --each /tmp/dir      # 例を 1 件ずつのファイルに書き出す（重さの切り分け用）
#   ruby gen_golden.rb --cases ../tests/basic.json --out /tmp/Basic.lean --module Natsuzora.Basic
#                                           # 共有テストなど、別の事例の一覧から書き出す

require 'json'
require 'open3'

FRONT = File.expand_path('.lake/build/bin/front', __dir__)
def option(name)
  i = ARGV.index(name)
  i && ARGV.delete_at(i) && ARGV.delete_at(i)
end

CASES = File.expand_path(option('--cases') || 'golden.json', __dir__)
OUT = File.expand_path(option('--out') || 'Natsuzora/RenderGolden.lean', __dir__)

ERRORS = {
  'SyntaxError' => 'parse', 'ParseError' => 'parse', 'ReservedWordError' => 'parse',
  'UndefinedVariable' => 'undefinedVariable',
  'TypeError' => 'type', 'NullValueError' => 'type', 'EmptyStringError' => 'type',
  'ShadowingError' => 'shadowing', 'IncludeError' => 'include', 'ContextError' => 'context'
}.freeze

def lean_string(str)
  body = str.each_char.map do |c|
    case c
    when '\\' then '\\\\'
    when '"' then '\\"'
    when "\n" then '\\n'
    when "\r" then '\\r'
    when "\t" then '\\t'
    else c.ord < 0x20 ? format('\\x%02x', c.ord) : c
    end
  end.join
  %("#{body}")
end

def lean_value(value)
  case value
  when nil then '.null'
  when true, false then ".bool #{value}"
  when Integer then ".int (#{value})"
  when Float then value == value.to_i ? ".int (#{value.to_i})" : '.float'
  when String then ".str #{lean_string(value)}"
  when Array then ".arr [#{value.map { |v| lean_value(v) }.join(', ')}]"
  when Hash then ".obj [#{value.map { |k, v| "(#{lean_string(k)}, #{lean_value(v)})" }.join(', ')}]"
  else raise "unsupported value: #{value.inspect}"
  end
end

# `template_hex`、`partials_hex` のバイト列（tests/README.md）
def hex_bytes(hex)
  [hex].pack('H*').force_encoding(Encoding::UTF_8)
end

def hex_case?(testcase)
  testcase.key?('template_hex') || testcase.key?('partials_hex')
end

# 読み込むテンプレートの本文：有効な UTF-8 なら、復号した文字列。無効なら nil
def effective_template(testcase)
  return testcase['template'] unless testcase.key?('template_hex')

  text = hex_bytes(testcase['template_hex'])
  text.valid_encoding? ? text : nil
end

# 読み込むパーシャルの本文：無効な UTF-8 は、字句解析に必ず失敗する `{[`（`RenderBytes.lean` の `partialSource`）
def effective_partials(testcase)
  plain = (testcase['partials'] || {}).dup
  (testcase['partials_hex'] || {}).each do |k, hex|
    text = hex_bytes(hex)
    plain[k] = text.valid_encoding? ? text : '{['
  end
  plain
end

def lean_bytes(hex)
  "[#{[hex].pack('H*').bytes.map { |b| format('0x%02X', b) }.join(', ')}]"
end

def lean_partials(partials)
  "[#{(partials || {}).map { |k, v| "(#{lean_string(k)}, #{lean_string(v)})" }.join(', ')}]"
end

def lean_outcome(testcase)
  if testcase.key?('expected')
    ".ok #{lean_string(testcase['expected'])}"
  else
    name = ERRORS.fetch(testcase['error']) { raise "unknown error name: #{testcase['error']}" }
    ".error .#{name}"
  end
end

# front の出力。err が真なら、パーシャルの解析結果（`Except.ok [...]` など）を返す。
def front_run(sources, err: false)
  return [] if sources.empty?

  input = sources.map { |t| JSON.generate(t) }.join("\n") << "\n"
  args = err ? [FRONT, '--err'] : [FRONT]
  out, status = Open3.capture2(*args, stdin_data: input)
  raise 'front failed' unless status.success?

  out.lines.map(&:chomp)
end

POLICY_FIELDS = {
  'forbidden_attrs' => 'forbiddenAttrs', 'forbidden_prefixes' => 'forbiddenPrefixes',
  'forbidden_element_attrs' => 'forbiddenElemAttrs', 'css_attrs' => 'cssAttrs', 'url_attrs' => 'urlAttrs',
  'url_parts' => 'urlParts', 'schemes' => 'schemes'
}.freeze

# 事例の `policy`（tests/README.md）を、Lean の方針の式にする。なければ空（既定の方針）。
def lean_policy(testcase)
  policy = testcase['policy']
  return '' if policy.nil?

  fields = policy.map do |key, edit|
    field = POLICY_FIELDS.fetch(key) { raise "unknown policy item: #{key}" }
    list = lambda do |k|
      items = (edit[k] || []).map do |v|
        v.is_a?(Array) ? "(#{lean_string(v[0])}, #{lean_string(v[1])})" : lean_string(v)
      end
      "[#{items.join(', ')}]"
    end
    fn = key == 'forbidden_element_attrs' ? 'editPairs' : 'editNames'
    "#{field} := #{fn} #{list.call('add')} #{list.call('remove')} defaultPolicy.#{field}"
  end
  " { defaultPolicy with #{fields.join(', ')} }"
end

def example_text(testcase, nodes, parsed_partials)
  data = lean_value(testcase['data'] || {})
  partials = effective_partials(testcase)
  list = nodes.sub(/\Asome /, '')
  tactic =
    if nodes == 'none' then 'render_stage_fail'
    elsif parsed_partials.empty? then "render_stage #{list}"
    else "render_stageP #{list} [#{parsed_partials.join(', ')}]"
    end
  return "/-- #{testcase['name']} -/\nexample : render #{lean_string(testcase['template'])} (#{data}) " \
         "#{lean_partials(partials)}#{lean_policy(testcase)} = #{lean_outcome(testcase)} := by\n  #{tactic}\n" unless hex_case?(testcase)

  # バイト列の入力：`renderBytes` の例。無効なテンプレートは、検査だけで構文エラー。有効なら、復号した
  # 文字列の `render` に直して、同じ 3 段で示す
  bytes = lean_bytes(testcase['template_hex'] || testcase['template'].unpack1('H*'))
  pbytes = (testcase['partials_hex'] || {}).map { |k, h| "(#{lean_string(k)}, #{lean_bytes(h)})" }
  pbytes += (testcase['partials'] || {}).map { |k, v| "(#{lean_string(k)}, #{lean_bytes(v.unpack1('H*'))})" }
  claim = "renderBytes #{bytes} (#{data}) [#{pbytes.join(', ')}] = #{lean_outcome(testcase)}"
  text = effective_template(testcase)
  body =
    if text.nil?
      "  have h : decodeUtf8 #{bytes} = none := by decide\n  exact renderBytes_none h _ _"
    else
      "  have h1 : decodeUtf8 #{bytes} = some (#{lean_string(text)}).toList := by decide\n" \
        "  have h2 : ([#{pbytes.join(', ')}] : List (String × List Nat)).map " \
        "(fun (k, b) => (k, partialSource b)) = #{lean_partials(partials)} := by decide\n" \
        "  rw [renderBytes_eval h1 h2]\n  #{tactic}"
    end
  "/-- #{testcase['name']} -/\nexample : #{claim} := by\n#{body}\n"
end

def generate_examples(cases_path)
  raw = JSON.parse(File.read(cases_path))
  cases = raw.is_a?(Hash) ? raw.fetch('tests') : raw
  nodes = front_run(cases.map { |c| effective_template(c) || '' })
  # パーシャルの解析結果は、全事例の分をまとめて 1 回で求める
  partial_sources = cases.flat_map { |c| effective_partials(c).values }
  partial_results = front_run(partial_sources, err: true).each
  cases.zip(nodes).map do |c, n|
    parsed = effective_partials(c).keys.map { |k| "(#{lean_string(k)}, #{partial_results.next})" }
    [c['name'], example_text(c, n, parsed)]
  end
end

def file_text(examples, source)
  <<~LEAN + examples.map(&:last).join("\n") + "\nend Natsuzora\n"
    import Natsuzora.RenderParsed
    import Natsuzora.RenderBytes

    /-! 自動生成：`gen_golden.rb` が `#{source}` から書き出す。手で直さない。

    `render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`、`RenderParsed.lean` の
    `render_stageP`）。各例の節点の列と、パーシャルの解析結果は、`front` が計算した値を書き込んである。 -/

    namespace Natsuzora

  LEAN
end

def camel(name)
  name.split('_').map(&:capitalize).join
end

case ARGV[0]
when '--each'
  dir = ARGV.fetch(1)
  Dir.mkdir(dir) unless Dir.exist?(dir)
  generate_examples(CASES).each_with_index do |(_, text), i|
    File.write(File.join(dir, format('g%02d.lean', i)), "import Natsuzora.RenderParsed\nopen Natsuzora\n\n#{text}")
  end
when '--shared'
  # 共有テスト（../tests/*.json）の全件を、Natsuzora/Shared/<名前>.lean に書き出す
  out_dir = File.expand_path('Natsuzora/Shared', __dir__)
  Dir.mkdir(out_dir) unless Dir.exist?(out_dir)
  total = 0
  Dir[File.expand_path('../tests/*.json', __dir__)].sort.each do |path|
    examples = generate_examples(path)
    name = camel(File.basename(path, '.json'))
    File.write(File.join(out_dir, "#{name}.lean"), file_text(examples, "tests/#{File.basename(path)}"))
    total += examples.size
  end
  puts "wrote #{total} examples to #{out_dir}"
else
  examples = generate_examples(CASES)
  File.write(OUT, file_text(examples, File.basename(CASES)))
  puts "wrote #{OUT} (#{examples.size} examples)"
end
