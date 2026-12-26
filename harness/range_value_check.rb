# frozen_string_literal: true

# 端が数でない Range の書き換え（source_rewrite_range_values.rb）の、ランダムな差分テスト（docs/decisions/2026-12-25-range-values.md）。
#
#   $CRUBY harness/range_value_check.rb [--seed N] [--count N]
#
# 端がオブジェクト（succ を持つものと持たないもの）・Symbol・同一性のある String・nil..nil・true と false の Range を作り、Range の
# メソッドを呼ぶ。書き換えの前と後を CRuby で動かし、意味論でも動かして、出力と終了のしかたが同じかを比べる。

require "etc"
require "optparse"
require_relative "runners"
require_relative "source_rewrite"
require_relative "rewrite_output"

opts = { seed: 1, count: 100 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class RangeProgram
  KINDS = {
    object: ["V.new(1)", "V.new(2)", "V.new(4)", "$v"],
    fixed: ["W.new(1)", "W.new(3)", "$w"],
    symbol: [":a", ":c", ":d", ":zz", ":b"],
    text: ["$s", "(+\"d\")", "(+\"az\")", "(+\"b\")", "$t"],
    word: ["\"a\"", "\"c\"", "\"e\""],
    nothing: ["nil"],
    truth: ["true", "false"],
    number: ["1", "3", "2.5"]
  }.freeze

  def initialize(rng) = @rng = rng

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p

  def source
    kinds = %i[object fixed symbol text].sample(random: @rng)
    @kinds = [kinds, kinds, kinds, pick(%i[object symbol text word nothing truth number])]
    out = ["class V\ninclude Comparable\nattr_reader :n\ndef initialize(n) = @n = n\ndef succ = V.new(@n + 1)\ndef <=>(o) = o.is_a?(V) ? @n <=> o.n : nil\ndef inspect = \"V\#{@n}\"\nend",
           "class W\n#{"include Comparable\n" if chance(0.5)}attr_reader :n\ndef initialize(n) = @n = n\ndef <=>(o) = o.is_a?(W) ? @n <=> o.n : nil\ndef inspect = \"W\#{@n}\"\nend",
           "$v = V.new(3)", "$w = W.new(2)", "$s = +\"a\"", "$t = +\"c\"", "$s << \"\"", "$t << \"\""]
    Array.new(@rng.rand(3..6)) { out << "begin\n#{statement}\nrescue StandardError => e\np e.class, e.message\nend" }
    "#{out.join("\n")}\n"
  end

  private

  def range
    kind = pick(@kinds)
    ends = Array.new(2) { chance(0.12) ? "nil" : pick(KINDS[kind]) }
    chance(0.1) ? "Range.new(#{ends.join(", ")}, #{chance(0.5)})" : "(#{ends[0]}#{pick(["..", "..", "..."])}#{ends[1]})"
  end

  def value = pick(KINDS[pick(@kinds)])

  # 終わりのない Range で止まらない呼び出し
  def statement
    case @rng.rand(27)
    when 0, 1 then "r = #{range}\np r.#{pick(%w[begin end exclude_end? first last min max minmax inspect])}"
    when 2 then "r = #{range}\np r.include?(#{value}), r.member?(#{value})"
    when 3 then "r = #{range}\np r.cover?(#{value}), r.cover?(#{range})"
    when 4 then "r = #{range}\np r === #{value}, r === #{range}"
    when 5 then "r = #{range}\ncase #{value}\nwhen r then p :in\nelse p :out\nend"
    when 6 then "p #{range}.first(#{@rng.rand(0..3)}), #{range}.take(#{@rng.rand(-1..2)})"
    when 7 then "r = #{range}\np r.to_a if r.end"
    when 8 then "r = #{range}\nr.each { |v| p v; break if v == #{value} } if r.end"
    when 9 then "r = #{range}\np r.map { |v| [v] }, r.select { |v| v != #{value} } if r.end"
    when 10 then "r = #{range}\np r.last(2), r.min(2), r.max(1) if r.begin && r.end"
    when 11 then "p #{range} == #{range}, #{range} != #{range}"
    when 12 then "p #{value}.clamp(#{range})"
    when 13 then "r = #{range}\nq = #{range}\np r.overlap?(q)"
    when 14 then "r = #{range}\np r.count, r.each_slice(2) { |v| p v }, r.reverse_each.to_a if r.begin && r.end"
    when 15 then "r = #{range}\nr.step(#{pick(%w[1 2 3])}) { |v| p v } if r.end"
    when 16 then "r = [#{range}, 5][0]\np r.class, r.is_a?(Range), Range === r\nputs \"\#{r}\", r.to_s, r unless [r.begin, r.end].any? { |e| e.is_a?(V) || e.is_a?(W) }"
    when 17 then "r = #{range}\np [*r, 0] if r.end"
    when 18 then "r = #{range}\nfor x in r do p x end if r.end"
    when 19 then "r = #{range}\np r.size"
    when 20 then "r = #{range}\nr.each_with_index { |v, i| p [i, v] } if r.end\np r.min_by { |v| v.inspect } if r.end"
    when 21 then "r = #{range}\np r.frozen?, r.dup.frozen?, r.clone.frozen?, r.dup == r, r.clone.equal?(r), r.dup.clone.frozen?"
    when 22 then "r = #{range}\nputs [r, [1, r]].inspect, [nil, [2]].inspect, r.inspect"
    when 23 then "a = #{pick(["[1, \"b\", nil, \"d\"]", "[nil, 0, 2.5, :c]", "[:a, :c, nil]"])}\nr = a[#{@rng.rand(4)}]..a[#{@rng.rand(4)}]\np r, r.begin, r.include?(a[1]), r.cover?(a[2])\np r.to_a if r.end"
    when 24 then "r = #{range}\np r.each.to_a, r.each.with_index.map { |v, i| [i, v] }, r.reverse_each.first(2) if r.begin && r.end"
    when 25 then "def at(n) = n < 0 ? nil : n\nx = #{pick(["\"abcdef\"", "[1, 2, 3, 4]"])}\np x[at(#{pick(%w[-1 0 1])})#{pick(%w[.. ...])}at(#{pick(%w[-1 1 2])})], x.slice(at(-1)..)"
    else "r = #{range}\np r.max { |a, b| b <=> a }, r.minmax"
    end
  end
end

rng = Random.new(opts[:seed])
compare_rewrites("range-value-check", Array.new(opts[:count]) { RangeProgram.new(rng).source }, "種 #{opts[:seed]}")
