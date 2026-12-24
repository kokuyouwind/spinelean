# frozen_string_literal: true

# Struct をふつうのクラスにする書き換え（StructBasePass）で、動きが変わらないかのランダムな差分テスト
# （docs/decisions/2026-12-25-struct-classes.md）。
#
#   $CRUBY harness/struct_base_check.rb [--seed N] [--count N]
#
# Struct のクラスをいくつかの書き方で作り、値の使い方を並べたプログラムを作って、書き換えの前と後を CRuby で動かす。
# 書き換えた後が意味論の対象外の印で止まるか、オブジェクトの番地を出したら（意味論はそこで止まる）、そこまでの出力を比べる。

require "optparse"
require_relative "source_rewrite"
require_relative "rewrite_output"

opts = { seed: 5, count: 800 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class StructBaseProgram
  BODIES = ["def sum2 = a.to_s + b.to_s", "def inspect = \"I(\#{a.inspect})\"", "def to_s = \"T(\#{a})\"", "def ==(o) = o.is_a?(self.class) && a == o.a", "def a = super.to_s", "def b=(v)\n    super(v + 1)\n  end",
            "def initialize(a, b = 7)\n    super\n  end", "def initialize(*r)\n    super(*r)\n    @extra = 1\n  end", "def initialize(b, a)\n    super(a, b)\n  end", "def each\n    yield 10\n    yield 20\n    self\n  end",
            "def size = 99", "def to_a = [:own]", "def show = \"<\#{to_s}>\"", "def swap\n    self.a, self.b = b, a\n    self\n  end", "def <=>(o) = a.to_s <=> o.a.to_s", "include Comparable\n  def <=>(o) = a.to_s <=> o.a.to_s",
            "def self.make(v) = new(v, v)", "attr_accessor :extra", "attr_reader :b", "def keep = (@b = 5; b)", "def hash = 1", "def eql?(o) = true", "def to_h = {own: 1}", "def values = [0]", "def [](i) = [:at, i]", "def []=(i, v)\n    self.a = [i, v]\n  end"].freeze
  VALUES = ["K.new(1, 2)", "K.new(1)", "K.new", "K[3, 4]", "K.new(nil, [1])", "K.new(\"s\", :t)", "K.new(1.0, 2)", "K.new(K.new(1, 2), 3)", "L.new(1, 2)", "L.new(2, 1)", "K.new(a: 1, b: 2)", "K.new({a: 1})", "(h = {a: 1}; K.new(h))", "K.new(1, 2, 3)"].freeze
  OTHERS = ["1", "nil", "[1, 2]", "{a: 1}", ":a", "\"b\"", "0", "-1", "5", "K.new(1, 2)", "L.new(1, 2)", "1.9"].freeze
  USES = ["x", "x.a", "x.b", "x.to_a", "x.to_h", "x.size", "x.length", "x.values", "x.members", "K.members", "x == y", "x != y", "x.eql?(y)", "x.hash == y.hash", "x.equal?(x)", "[x].include?(y)", "[x, y].uniq.size", "{x => 1}[y]",
          "x[y]", "x[0]", "x[:b]", "x[\"a\"]", "x[-2]", "x[2]", "x[:zz]", "x.dig(:a)", "x.dig(y)", "x.dig(1, 0)", "x.values_at(0, 1)", "x.values_at(1, -1)", "x.map { |v| [v] }", "x.each { |v| p v }.class", "x.each_pair { |k, v| p [k, v] }.class",
          "x.select { |v| v }", "x.first", "x.count", "x.include?(1)", "x.each_with_index.to_a", "x.to_a.reverse", "x.sum { |v| v.to_s.size }", "x.inject { |s, v| [s, v] }", "x.zip([1, 2])", "x.entries", "x.to_h { |k, v| [v, k] }",
          "x.a = y; x", "x[0] = y; x", "x[:b] = y; x", "x[y] = 1; x", "x[1] += 1; x", "x[:a] ||= 5; x", "x.b += 1; x", "x.dup", "z = x.dup; z.a = 0; [x, z]", "x.freeze; x.a = 1", "x.a = x; x", "x.b = [x]; x",
          "\"\#{x}\"", "x.to_s", "x.inspect", "puts x", "print x, \"\\n\"", "[x, [y]]", "{k: x}", "x.class", "x.class == y.class", "x.is_a?(Struct)", "x.is_a?(Enumerable)", "x.instance_of?(K)", "Struct === x", "x.nil?", "x.frozen?",
          "case x\n when Struct then :s\n else :o\n end", "case x\n in [a, b] then [b, a]\n else :no\n end", "case x\n in {a: Integer => n} then n\n else :no\n end", "case x\n in K[a, *] then a\n else :no\n end", "s, t = *x; [t, s]", "[*x]",
          "x.sum2", "x.show", "x.swap", "x < y", "[x, y].min", "[x, y].sort.first", "K.make(4)", "x.extra", "x.keep", "x.zork", "x.a(1)", "x.sort_by { |v| v.to_s }", "x.min_by { |v| v.to_s }", "x.respond_to?(:a)"].freeze

  def initialize(rng)
    @rng = rng
  end

  def pick(xs) = xs[@rng.rand(xs.size)]

  def source
    body = Array.new(@rng.rand(3)) { pick(BODIES) }.uniq { _1[/def (?:self\.)?([^\s(]+)/, 1] || _1 }.map { "  #{_1}\n" }.join
    keyed = pick(["", "", "", ", keyword_init: true", ", keyword_init: false"])
    top = pick(["class X < Struct; end\nK = X.new(:a, :b#{keyed}) do\n#{body}end\n", "class X < Struct\n  def common = 1\nend\nclass K < X.new(:a, :b#{keyed})\n#{body}end\n", "class X < Struct\n#{body}end\nK = X.new(:a, :b#{keyed})\n"])
    top += pick(["L = X.new(:a, :b)\n", "class L < K; end\n", "class L < K\n  def b = [super]\nend\n", "class L < K\n  attr_accessor :b\n  def keep = (@a = 5; a)\nend\n"])
    top + Array.new(3) do
      x, y = pick(VALUES), pick(VALUES + OTHERS)
      "begin\n x = #{x}\n y = #{y}\n #{result(pick(USES))}\nrescue NoMethodError, NameError, TypeError, ArgumentError, IndexError, FrozenError => e\n p e.class.to_s\nend\n"
    end.join
  end

  def result(use)
    return use if use.start_with?("puts ", "print ")

    *first, last = use.start_with?("case ") ? [use] : use.split("; ")
    [*first, "r = (#{last})", "p r"].join("\n ")
  end
end

# 書き換えた後の出力 after が、前と同じか、意味論が止まる所まで同じか
def same?(before, after, status)
  return before == after if status == 0
  return before.start_with?(after) if status == 3

  false
end

# 後が、意味論が値を定めないオブジェクトの番地を出すところまで
def until_address(text) = text.lines.take_while { |l| !l.match?(/#<\w+:0x/) }.join

rng = Random.new(opts[:seed])
changed = 0
opts[:count].times do |i|
  source = StructBaseProgram.new(rng).source
  next unless Prism.parse(source).success?

  rewritten = SourceRewrite.structs(source)
  next if rewritten == source || !rewritten.include?("class Struct__sr_base")

  before, status = output(source)
  next unless status == 0

  changed += 1
  after, status = output(rewritten)
  next if same?(before, after, status)

  short = until_address(after)
  next if short != after && before.start_with?(short)

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
  abort "struct-base-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
abort "struct-base-check: 比べられたものが少なすぎます（#{changed} 本）" if changed < opts[:count] / 10
puts "struct-base-check: #{opts[:count]} 本を作り、書き換えて動かせた #{changed} 本は、対象外で止まるまで全部同じ"
