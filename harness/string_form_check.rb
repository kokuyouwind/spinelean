# frozen_string_literal: true

# String のメソッドの書き換え（harness/source_rewrite_strings.rb）と、計算で作った文字列を後で書き換える形
# （harness/fresh_strings.rb）のランダムな差分テスト（docs/decisions/2026-12-25-string-forms.md）。
#
#   $CRUBY harness/string_form_check.rb [--seed N] [--count N]

require_relative "random_compare"

seed = 1
count = 160
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/string_form_check.rb [--seed N] [--count N]"
  end
end

class StringFormProgram
  PIECES = ["a", "b", "c1", "é", " ", "  ", "\n", "\n\n", "\t", "-", ".", "/", "'", "\\", "x.y", "\0", "\v"].freeze
  # 1文字のものと2文字のもの。正規表現で特別な意味を持つ文字も入れる
  PATTERNS = ["a", ".", "-", "'", "/", "\\", " ", "\n", "x.", "c1", "[", "#"].map(&:inspect).freeze
  REPLACEMENTS = ['"\\\\\\\\"', '"[\\\\&]"', '"\\\\0\\\\0"', '"\\\\1x"', '"\\\\\\\\&"', '"\\\\q"', '"é\\\\0"', '"-"', '"#{k}\\\\0"'].freeze
  READS = ["to_a", "sum", "first", "first(2)", "map { |b| b.inspect }", "with_index.map { |b, i| [i, b] }", "with_index(1).to_a", "each_with_index.to_a", "min", "max", "count",
           "select { |b| b != 97 }", "each_with_object([]) { |b, a| a << b }", "include?(97)", "to_a.size", "size"].freeze
  MAKERS = ['[s, "z"].join("-")', '["q"].map { |e| e + s }[0]', '[s].map(&:upcase)[0]', '"%s!" % s', 's.split("-").map { |w| w + "." }.join', 'Array.new(2) { |i| "n#{i}" + s }[1]',
            '[s, s].filter_map { |e| e + "?" }.last'].freeze
  EDITS = ['t << "+"', "t.upcase!", 't.sub!("a", "A")', 't.insert(0, "^")', "t.reverse!", 't.concat("1", "2")', "t.clear", "t.squeeze!"].freeze

  def initialize(rng) = @rng = rng

  def source
    body = Array.new(6 + @rng.rand(6)) { "  #{statement}\n" }.join
    calls = Array.new(5) { "f(#{text.inspect}, #{pick(%w[-1 0 1 2 3])}, #{pick(['"k"', '"\\\\\\\\"'])})\n" }.join
    "def f(s, n, k)\n#{body}end\n#{calls}"
  end

  private

  def text = Array.new(@rng.rand(7)) { pick(PIECES) }.join

  def statement
    case @rng.rand(16)
    when 0, 1 then "p s.split(#{pick(["nil", '" "'])}, #{pick(%w[n 1 2 3 0 -1])})"
    when 2 then "p s.split(nil)"
    when 3, 4 then "p s.#{pick(%w[each_byte each_codepoint])}.#{pick(READS)}"
    when 5 then "s.each_byte.with_index { |b, i| print b, i }\n  puts"
    when 6 then "p s.#{pick(%w[lines each_line])}(\"\"#{pick(["", ", chomp: true", ", chomp: false"])}).to_a"
    when 7 then "p(s.each_line(\"\"#{pick(["", ", chomp: true"])}) { |l| p l })"
    when 8, 9 then "p s.#{pick(%w[sub gsub])}(#{pick(PATTERNS)}, #{pick(REPLACEMENTS)})"
    when 10 then "t = s.dup\n  p t.#{pick(%w[sub! gsub!])}(#{pick(PATTERNS)}) { |m| \"<\#{m}>\" }, t"
    when 11, 12, 13 then "t = #{pick(MAKERS)}\n  u = #{pick(["t", "t.dup", "[t]"])}\n  #{pick(EDITS)}\n  p t, u, s"
    when 14 then "x = [s, k].map { |e| e + \"_\" }\n  x[0] << \"!\"\n  p x, x.sort, x.uniq.size, x.max, x.include?(\"k_\"), x.join(\"|\"), x.index(x[1])"
    else "p s.split(/[-.]/), s.gsub(/([a-c])/) { $1.upcase }"
    end
  end

  def pick(xs) = xs[@rng.rand(xs.size)]
end

rng = Random.new(seed)
RandomCompare.compare("string-form-check", seed, Array.new(count) { StringFormProgram.new(rng).source })
