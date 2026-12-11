#!/usr/bin/env ruby
# frozen_string_literal: true

# `Natsuzora/Spec/ContractBnf.lean` の文法（`bnfdoc contract-json`）を、Lean ワーカー（`contract_worker`）と、無作為の入力で照合する。
#
# 文法は、トークンの並びと行の構造を表す。入力は、トークンの列：
#   - 文法から無作為に導出した文（ワーカーは、受け入れる）
#   - 導出した文を、トークンの削除、挿入、入れ替えで壊したもの（文法の照合とワーカーの結果が、一致する）
# 文脈自由文法で書けない制約は、入力から除く：フィールド名と型名は、重複しないように作る。型参照（型名の使用）は、
# 定義が要るので、入力に入れない。予約された識別子（`type`、`string` など）が重なる、壊した入力は、比べない。
#
# 使い方: ruby check_contract_bnf.rb [件数] [乱数の種] [--dump FILE]
#   --dump FILE: 比べた入力を、差分テスト（`NATSUZORA_CONTRACT_DIFFTEST_CASES`）の JSONL に書き出す。Rust と Ruby の照合に使う

require 'json'
require 'open3'
require 'set'

DIR = __dir__
BIN = File.join(DIR, '.lake/build/bin')
dump_at = ARGV.index('--dump')
DUMP = dump_at && ARGV.slice!(dump_at, 2).last
COUNT = (ARGV[0] || 3000).to_i
SEED = (ARGV[1] || 1).to_i

grammar = JSON.parse(IO.popen([File.join(BIN, 'bnfdoc'), 'contract-json'], &:read))['rules']
RULES = grammar.to_h { |r| [r['name'], r['body']] }
TOKEN_RULES = { 'type_name' => :typeName, 'field_name' => :ident, 'comment' => :comment, 'newline' => :newline }.freeze
LITERALS = {
  '{' => [[:lbrace]], '}' => [[:rbrace]], '[]' => [[:lbracket], [:rbracket]], '->' => [[:arrow]], ':' => [[:colon]],
  '+' => [[:plus]], '-' => [[:minus]], '*' => [[:star]], '?' => [[:question]], '!' => [[:excl]]
}.merge(%w[type string integer bool scalar].to_h { |w| [w, [[:ident, w]]] }).freeze

# トークンの列を、文法で照合する
class Matcher
  def initialize(tokens)
    @tokens = tokens
    @memo = {}
  end

  def accepts? = ends(RULES.fetch('contract_file'), 0).include?(@tokens.size)

  def ends(ex, i)
    key = [ex.object_id, i]
    return @memo[key] if @memo.key?(key)

    @memo[key] = compute(ex, i)
  end

  private

  def compute(ex, i)
    case ex['t']
    when 'lit'
      toks = LITERALS.fetch(ex['s'])
      matches = toks.each_with_index.all? { |t, k| (tk = @tokens[i + k]) && tk[0] == t[0] && (t[1].nil? || tk[1] == t[1]) }
      matches ? Set[i + toks.size] : Set.new
    when 'ref'
      name = ex['n']
      if TOKEN_RULES.key?(name)
        (tk = @tokens[i]) && tk[0] == TOKEN_RULES[name] ? Set[i + 1] : Set.new
      else
        ends(RULES.fetch(name), i)
      end
    when 'seq' then ex['es'].reduce(Set[i]) { |acc, e| acc.flat_map { |j| ends(e, j).to_a }.to_set }
    when 'alt' then ex['es'].flat_map { |e| ends(e, i).to_a }.to_set
    when 'opt' then ends(ex['e'], i) | Set[i]
    when 'star' then closure(ex['e'], i)
    when 'plus' then ends(ex['e'], i).flat_map { |j| closure(ex['e'], j).to_a }.to_set
    else raise "未対応の式: #{ex['t']}"
    end
  end

  def closure(e, i)
    seen = Set[i]
    todo = [i]
    until todo.empty?
      ends(e, todo.pop).each { |j| todo << j if seen.add?(j) }
    end
    seen
  end
end

# 文法からの無作為な導出。型参照（型名の使用）は作らない
class Generator
  def initialize(rng)
    @rng = rng
    @fresh = 0
    @min = {}
  end

  def sentence = derive(RULES.fetch('contract_file'), 'contract_file', 14)

  private

  def derive(ex, rule, budget)
    case ex['t']
    when 'lit' then LITERALS.fetch(ex['s']).map(&:dup)
    when 'ref' then reference(ex['n'], budget)
    when 'seq' then ex['es'].flat_map { |e| derive(e, rule, budget) }
    when 'alt'
      alts = ex['es'].reject { |e| e['t'] == 'ref' && e['n'] == 'type_name' && %w[type array_type].include?(rule) }
      pick = budget <= 0 ? alts.min_by { |e| minlen(e) } : alts.sample(random: @rng)
      derive(pick, rule, budget - 1)
    when 'opt' then budget > 0 && @rng.rand < 0.5 ? derive(ex['e'], rule, budget - 1) : []
    when 'star' then Array.new(budget > 0 ? @rng.rand(0..2) : 0) { derive(ex['e'], rule, budget - 1) }.flatten(1)
    else raise "未対応の式: #{ex['t']}"
    end
  end

  def reference(name, budget)
    case TOKEN_RULES[name]
    when :typeName then [[:typeName, "T#{@fresh += 1}"]]
    when :ident then [[:ident, "f#{@fresh += 1}"]]
    when :comment then [[:comment]]
    when :newline then [[:newline]]
    else derive(RULES.fetch(name), name, budget - 1)
    end
  end

  def minlen(ex)
    @min[ex.object_id] ||= begin
      @min[ex.object_id] = 1000
      case ex['t']
      when 'lit' then LITERALS.fetch(ex['s']).size
      when 'ref' then TOKEN_RULES.key?(ex['n']) ? 1 : minlen(RULES.fetch(ex['n']))
      when 'seq' then ex['es'].sum { |e| minlen(e) }
      when 'alt' then ex['es'].map { |e| minlen(e) }.min
      when 'plus' then minlen(ex['e'])
      else 0
      end
    end
  end
end

STRUCTURAL = %i[plus minus star colon lbrace rbrace lbracket rbracket question excl arrow newline comment].freeze

def mutate(tokens, rng)
  toks = tokens.map(&:dup)
  rng.rand(1..3).times do
    case rng.rand(4)
    when 0 then toks.delete_at(rng.rand(toks.size)) unless toks.empty?
    when 1 then toks.insert(rng.rand(toks.size + 1), [STRUCTURAL.sample(random: rng)])
    when 2 then toks.insert(rng.rand(toks.size + 1), [:ident, "g#{rng.rand(1000)}"])
    else
      if toks.size > 1
        i = rng.rand(toks.size - 1)
        toks[i], toks[i + 1] = toks[i + 1], toks[i]
      end
    end
  end
  toks
end

# トークンの列を、テキストにする。コメントのあとが改行でなければ、テキストにできない
def render(tokens)
  out = +''
  tokens.each_with_index do |t, i|
    out << case t[0]
           when :newline then "\n"
           when :comment then (n = tokens[i + 1]) && n[0] != :newline ? (return nil) : '# c '
           when :plus then '+ ' when :minus then '- ' when :star then '* ' when :colon then ': '
           when :lbrace then '{ ' when :rbrace then '} ' when :lbracket then '[ ' when :rbracket then '] '
           when :question then '? ' when :excl then '! ' when :arrow then '-> '
           else "#{t[1]} "
           end
  end
  out
end

# 予約された識別子が重なる（フィールド名として重複しうる）
def ambiguous?(tokens)
  words = tokens.select { |t| t[0] == :ident && !t[1].match?(/\A[fg]\d+\z/) }.map { |t| t[1] }
  words.tally.any? { |w, n| n > 1 && %w[type string integer bool scalar].include?(w) }
end

class Worker
  def initialize
    @in, @out, = Open3.popen2(File.join(BIN, 'contract_worker'))
    @id = 0
  end

  def accepts?(text)
    @in.puts(JSON.generate({ id: @id += 1, schema: text }))
    @in.flush
    JSON.parse(@out.gets)['ok']
  end
end

rng = Random.new(SEED)
gen = Generator.new(rng)
worker = Worker.new
dump = DUMP && File.open(DUMP, 'w')
bad = []
checked = skipped = positives = accepted_mutated = 0
COUNT.times do |n|
  base = gen.sentence
  [[base, true], [mutate(base, rng), false]].each do |tokens, positive|
    text = render(tokens)
    if text.nil? || (!positive && ambiguous?(tokens))
      skipped += 1
      next
    end
    checked += 1
    dump&.puts(JSON.generate({ schema: text }))
    positives += 1 if positive
    expected = Matcher.new(tokens).accepts?
    actual = worker.accepts?(text)
    accepted_mutated += 1 if !positive && actual
    next if expected == actual

    bad << { grammar: expected, worker: actual, text: text, tokens: tokens.map { |t| t.compact.join(':') }.join(' ') } if bad.size < 5
  end
  warn "#{n + 1}/#{COUNT}" if ((n + 1) % 1000).zero?
end
dump&.close
puts "入力 #{checked} 件（導出した文 #{positives} 件、壊した文 #{checked - positives} 件、うち、受け入れられた壊した文 #{accepted_mutated} 件、比べなかったもの #{skipped} 件）、不一致 #{bad.size} 件"
bad.each { |b| puts JSON.pretty_generate(b) }
exit(bad.empty? ? 0 : 1)
