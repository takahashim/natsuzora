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
#   ruby gen_golden.rb --each /tmp/dir      # 例を 1 件ずつのファイルに書き出す（重さの切り分け用）

require 'json'
require 'open3'

FRONT = File.expand_path('.lake/build/bin/front', __dir__)
CASES = File.expand_path('golden.json', __dir__)
OUT = File.expand_path('Natsuzora/RenderGolden.lean', __dir__)

ERRORS = {
  'SyntaxError' => 'parse', 'ParseError' => 'parse', 'ReservedWordError' => 'parse',
  'UndefinedVariable' => 'undefinedVariable',
  'TypeError' => 'type', 'NullValueError' => 'type', 'EmptyStringError' => 'type',
  'ShadowingError' => 'shadowing', 'IncludeError' => 'include'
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

def front_nodes(templates)
  input = templates.map { |t| JSON.generate(t) }.join("\n") << "\n"
  out, status = Open3.capture2(FRONT, stdin_data: input)
  raise 'front failed' unless status.success?

  out.lines.map(&:chomp)
end

def example_text(testcase, nodes)
  data = lean_value(testcase['data'] || {})
  claim = "render #{lean_string(testcase['template'])} (#{data.start_with?('.obj') ? data : ".obj []"}) " \
          "#{lean_partials(testcase['partials'])} = #{lean_outcome(testcase)}"
  tactic = nodes == 'none' ? 'render_stage_fail' : "render_stage #{nodes.sub(/\Asome /, '')}"
  "/-- #{testcase['name']} -/\nexample : #{claim} := by\n  #{tactic}\n"
end

cases = JSON.parse(File.read(CASES))
nodes = front_nodes(cases.map { |c| c['template'] })
examples = cases.zip(nodes).map { |c, n| [c['name'], example_text(c, n)] }

if ARGV[0] == '--each'
  dir = ARGV.fetch(1)
  Dir.mkdir(dir) unless Dir.exist?(dir)
  examples.each_with_index do |(_, text), i|
    File.write(File.join(dir, format('g%02d.lean', i)), "import Natsuzora\nopen Natsuzora\n\n#{text}")
  end
else
  File.write(OUT, <<~LEAN + examples.map(&:last).join("\n") + "\nend Natsuzora\n")
    import Natsuzora.RenderExamples

    /-! 自動生成：`gen_golden.rb` が `golden.json` から書き出す。手で直さない。

    `render` の例を、3 段に分けて示す（`RenderExamples.lean` の `render_stage`）。
    各例の節点の列は、`front` が計算した値を書き込んである。 -/

    namespace Natsuzora

  LEAN
  puts "wrote #{OUT} (#{examples.size} examples)"
end
