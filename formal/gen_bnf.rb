#!/usr/bin/env ruby
# frozen_string_literal: true

# spec/bnf.md、spec/spec.md の文法ブロックを、`Natsuzora/Spec/Bnf.lean` の値から、spec/contract-bnf.md の文法ブロックを、
# `Natsuzora/Spec/ContractBnf.lean` の値から書き出す（`bnfdoc show`、`bnfdoc contract-show`）。
#
# 各ブロックの直前に `<!-- bnf: 規則名... -->` を書くと、そのブロックの中身が、その規則の EBNF になる（`*` は全規則）。
# bnf.md では、すべての規則が、ちょうど 1 つのブロックに現れなければならない。spec.md は、一部の規則だけでもよい。
#
# 使い方:
#   cd formal && lake build bnfdoc && ruby gen_bnf.rb          # 書き出す
#   ruby gen_bnf.rb --check                                    # 最新か確かめる（CI）

require 'json'

DIR = __dir__
BNF = File.expand_path('../spec/bnf.md', DIR)
SPEC = File.expand_path('../spec/spec.md', DIR)
CONTRACT_BNF = File.expand_path('../spec/contract-bnf.md', DIR)
BIN = File.join(DIR, '.lake/build/bin/bnfdoc')

abort 'bnfdoc がない（lake build bnfdoc）' unless File.exist?(BIN)

all = JSON.parse(IO.popen([BIN, 'json'], &:read))['rules'].map { |r| r['name'] }
contract_all = JSON.parse(IO.popen([BIN, 'contract-json'], &:read))['rules'].map { |r| r['name'] }
errors = []

# `<!-- bnf: 規則名... -->` のあとのブロックを書き出す。`*` は、すべての規則（bnf.md の順）。
def render(path, all, errors, strict, show = 'show')
  doc = File.read(path)
  used = []
  updated = doc.gsub(/<!-- bnf: ([A-Za-z_0-9 *]+) -->\n```(?:bnf|ebnf)\n.*?```/m) do
    names = Regexp.last_match(1).split
    names = all if names == ['*']
    used.concat(names)
    text = IO.popen([BIN, show, *names], &:read)
    abort "bnfdoc show #{names.join(' ')} が失敗" unless $?.success?
    "<!-- bnf: #{Regexp.last_match(1)} -->\n```bnf\n#{text}```"
  end
  (used - all).each { |n| errors << "#{File.basename(path)}: 文法にない規則: #{n}" }
  if strict
    (all - used).each { |n| errors << "#{File.basename(path)}: ブロックに現れない規則: #{n}" }
    used.tally.each { |n, c| errors << "#{File.basename(path)}: 規則が複数のブロックに現れる: #{n}" if c > 1 }
  end
  [doc, updated]
end

results = [[BNF, true, all, 'show'], [SPEC, false, all, 'show'],
           [CONTRACT_BNF, true, contract_all, 'contract-show']].map do |path, strict, names, show|
  doc, updated = render(path, names, errors, strict, show)
  [path, doc, updated]
end
unless errors.empty?
  warn errors
  exit 1
end

if ARGV.include?('--check')
  stale = results.select { |_, doc, updated| doc != updated }.map { |path, *| File.basename(path) }
  if stale.empty?
    puts "文法ブロックは最新（規則 #{all.size} 件、bnf.md と spec.md。Contract は #{contract_all.size} 件）"
  else
    warn "文法ブロックが古い（#{stale.join(', ')}）: ruby formal/gen_bnf.rb を実行する"
    exit 1
  end
else
  results.each { |path, _, updated| File.write(path, updated) }
  puts "wrote bnf.md、spec.md、contract-bnf.md の文法ブロック（規則 #{all.size} 件、Contract #{contract_all.size} 件）"
end
