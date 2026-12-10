#!/usr/bin/env ruby
# frozen_string_literal: true

# `Natsuzora/Spec/` が閉じていることを検査する（spec/formal.md の「形式仕様の書き方」）。
#
# - import は `Natsuzora.Spec.*` だけ
# - 定理も、実装の道具（partial、implemented_by、opaque、axiom、sorry、native_decide、unsafe）も使わない
#   （コメントと文字列の中は除く）

DIR = File.expand_path('Natsuzora/Spec', __dir__)
FORBIDDEN = %w[theorem lemma corollary partial implemented_by opaque axiom sorry native_decide unsafe instance
               macro syntax elab].freeze

def strip_comments(text)
  out = +''
  depth = 0
  i = 0
  while i < text.size
    if text[i, 2] == '/-'
      depth += 1
      i += 2
    elsif depth.positive? && text[i, 2] == '-/'
      depth -= 1
      i += 2
    elsif depth.zero? && text[i, 2] == '--'
      i += 1 while i < text.size && text[i] != "\n"
    else
      out << text[i] if depth.zero?
      i += 1
    end
  end
  out.gsub(/"(?:[^"\\]|\\.)*"/, '""')
end

errors = []
files = Dir[File.join(DIR, '*.lean')].sort
abort "#{DIR} にファイルがない" if files.empty?
files.each do |f|
  name = File.basename(f)
  body = strip_comments(File.read(f))
  body.scan(/^import\s+(\S+)/).flatten.each do |m|
    errors << "#{name}: import #{m}（Natsuzora.Spec.* だけ使える）" unless m.start_with?('Natsuzora.Spec.')
  end
  FORBIDDEN.each do |w|
    errors << "#{name}: `#{w}` は使えない" if body.match?(/(?<![\w.])#{w}(?![\w'])/)
  end
end
unless errors.empty?
  warn errors
  exit 1
end
puts "Spec/: #{files.size} ファイルが閉じている"
