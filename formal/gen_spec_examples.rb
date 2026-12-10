#!/usr/bin/env ruby
# frozen_string_literal: true

# spec/spec.md の例を Lean の定理にする。
#
# 1. 正例・誤例（`- 正:`、`- 誤:` の行と、§4.1 の表の例）→ Natsuzora/SpecAccepts.lean
#    正例は `Accepts src`、誤例は `¬ Accepts src`（`bnf.md` の字句規則と文法に合うか）。
# 2. ```ntzr-example の JSON 行（§3.3、§3.4、§4.3、§4.4 の表と例）→ spec_examples.json
#    → gen_golden.rb が Natsuzora/SpecRender.lean に書き出す（`render` の定理）。
#
# 使い方:
#   ruby gen_spec_examples.rb          # 書き出す（check.sh のあとに実行する。front が要る）
#   ruby gen_spec_examples.rb --check  # 書き出したものが最新か確かめる（CI）

require 'json'

DIR = __dir__
SPEC = File.expand_path('../spec/spec.md', DIR)
ACCEPTS = File.join(DIR, 'Natsuzora/SpecAccepts.lean')
CASES = File.join(DIR, 'spec_examples.json')
RENDER = File.join(DIR, 'Natsuzora/SpecRender.lean')

# §4.1 の表のうち、単独で完結するタグ（ブロックの開きや閉じは、それだけでは受理されない）
SKIP_ROWS = %w[ifブロック unlessブロック eachブロック elseタグ ブロック終了].freeze

def lean_string(str)
  body = str.each_char.map do |c|
    case c
    when '\\' then '\\\\'
    when '"' then '\\"'
    when "\n" then '\\n'
    when "\r" then '\\r'
    when "\t" then '\\t'
    else c
    end
  end.join
  %("#{body}")
end

# 括弧書き（注釈）を除いて、バッククォートで囲んだ部分を取り出す
def spans(text)
  text.gsub(/（[^）]*）/, '').scan(/`([^`]+)`/).flatten
end

lines = File.read(SPEC).lines
examples = [] # [kind, src, 条項の行番号]
section = nil
lines.each_with_index do |line, i|
  section = line[/\A### (\d+\.\d+)/, 1] || section
  if (m = line.match(/\A- (正|誤): (.*)/))
    spans(m[2]).each { |s| examples << [m[1] == '正' ? :accepts : :rejects, s, i + 1] }
  elsif section == '4.1' && line.start_with?('|') && (cols = line.split('|').map(&:strip)) && cols.size >= 4 && cols[2].start_with?('`')
    next if SKIP_ROWS.include?(cols[1])

    spans(cols[2]).each { |s| examples << [:accepts, s, i + 1] }
  end
end
abort 'spec.md から例が読めない' if examples.size < 20

accepts = +<<~LEAN
  import Natsuzora.SpecLemmas

  /-! 自動生成：`gen_spec_examples.rb` が `spec/spec.md` の例（`- 正:`、`- 誤:` の行と、§4.1 の表）から
  書き出す。手で直さない。

  正例は字句規則と文法に合い（`Accepts`）、誤例は合わない。 -/

  namespace Natsuzora

LEAN
examples.each do |kind, src, line|
  claim = kind == :accepts ? 'Accepts' : '¬ Accepts'
  lemma = kind == :accepts ? 'accepts_of_front' : 'not_accepts_of_front'
  want = kind == :accepts
  accepts << "/-- spec.md:#{line} -/\nexample : #{claim} #{lean_string(src)} :=\n  #{lemma} (by decide)\n\n"
end
accepts << "end Natsuzora\n"

cases = []
in_block = false
lines.each do |line|
  if line.start_with?('```ntzr-example') then in_block = true
  elsif in_block && line.start_with?('```') then in_block = false
  elsif in_block then cases << JSON.parse(line)
  end
end
abort 'ntzr-example が読めない' if cases.size < 30
names = cases.map { |c| c['name'] }
abort "例の名前が重複している: #{names.tally.select { |_, v| v > 1 }.keys}" if names.uniq.size != names.size
cases_json = JSON.pretty_generate({ 'description' => 'spec/spec.md の ntzr-example（gen_spec_examples.rb が書き出す）',
                                    'tests' => cases }) + "\n"

if ARGV.include?('--check')
  stale = []
  stale << ACCEPTS unless File.exist?(ACCEPTS) && File.read(ACCEPTS) == accepts
  stale << CASES unless File.exist?(CASES) && File.read(CASES) == cases_json
  unless stale.empty?
    warn "spec.md の例から書き出したファイルが古い: #{stale.join(', ')}（ruby gen_spec_examples.rb を実行する）"
    exit 1
  end
  puts "spec.md の例: 正誤 #{examples.size} 件、評価 #{cases.size} 件が最新"
else
  File.write(ACCEPTS, accepts)
  File.write(CASES, cases_json)
  system('ruby', File.join(DIR, 'gen_golden.rb'), '--cases', CASES, '--out', RENDER) || abort('gen_golden.rb が失敗')
  puts "wrote #{ACCEPTS} (#{examples.size} 件)"
end
