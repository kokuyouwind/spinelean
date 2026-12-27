# frozen_string_literal: true

# Struct と Data をふつうのクラスにする書き換え（StructBasePass・DataBasePass）で、動きが変わらないかのランダムな差分テスト
# （docs/decisions/2026-12-25-struct-classes.md・2026-12-28-definition-names.md）。
#
#   $CRUBY harness/struct_base_check.rb [--seed N] [--count N] [--kind struct|data]
#
# Struct のクラスをいくつかの書き方で作り、値の使い方を並べたプログラムを作って、書き換えの前と後を CRuby で動かす。
# 書き換えた後が意味論の対象外の印で止まるか、オブジェクトの番地を出したら（意味論はそこで止まる）、そこまでの出力を比べる。

require "optparse"
require_relative "source_rewrite"
require_relative "rewrite_output"

opts = { seed: 5, count: 800, kinds: %w[struct data] }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
  o.on("--kind KIND", %w[struct data]) { opts[:kinds] = [_1] }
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

class DataBaseProgram
  BODIES = ["def initialize(a:, b: 7) = super", "def initialize(a:, b: 7)\n    super(a: a, b: b)\n  end", "def initialize(b:, a: nil) = super(a: b, b: a)", "def initialize(a: 1, b: 2, c: 3)\n    super(a: a * 2, b: c)\n  end", "def initialize(a:, b:)\n    @seen = a\n    super\n  end",
            "def initialize(a:, b: 0)\n    super\n    @late = 1\n  end", "def initialize(**kw) = super(**kw)", "def initialize(**kw)\n    kw[:b] ||= 5\n    super\n  end", "def initialize(a:, **r) = super(a: a, b: r.size)", "def initialize(a:, b: 1) = super(a: a)", "def initialize(a:, b: a) = super", "def initialize(a:, b: 3)\n    raise ArgumentError, \"bad\" if a.nil?\n    super\n  end",
            "def initialize(a: 4, b: self.class) = super", "def initialize(b: 1, a:)\n    p frozen?\n    super\n    p frozen?\n  end", "def initialize(a:, b: 2)\n    p a\n  end", "def initialize(a, b = 1)\n    super(a: a, b: b)\n  end",
            "def inspect = \"I(\#{a.inspect})\"", "def inspect = super + \"!\"", "def to_s = \"T(\#{a})\"", "def to_h = super.merge(z: 1)", "def to_h = {own: 1}", "def a = super.to_s", "def a = [@a, 1]", "def b = 9", "def ==(o) = o.is_a?(self.class) && a == o.a", "def hash = 1", "def eql?(o) = true",
            "def sum2 = a.to_s + b.to_s", "def seen = @seen", "def keep = (@k = 1)", "def grow(v) = with(b: v)", "def again = self.class.new(b, a)", "def self.make(v) = new(v, v)", "def self.keys(v) = new(b: v, a: 0)", "def self.lone(v) = new(v)", "def <=>(o) = a.to_s <=> o.a.to_s", "include Comparable\n  def <=>(o) = a.to_s <=> o.a.to_s",
            "def members = [:m]", "def deconstruct = [b, a]", "def deconstruct_keys(k) = {a: 0}", "def with(a: 5) = K.new(a: a, b: b)"].freeze
  VALUES = ["K.new(1, 2)", "K.new(1)", "K.new", "K[3, 4]", "K[b: 3, a: 4]", "K.new(nil, [1])", "K.new(\"s\", :t)", "K.new(1.0, 2)", "K.new(K.new(1, 2), 3)", "L.new(1, 2)", "L.new(2)", "K.new(a: 1, b: 2)", "K.new(b: 1, a: 2)", "K.new(a: 1)", "K.new({a: 1})", "K.new({a: 1}, 2)", "K.new(1, 2, 3)",
            "K.new(1, b: 2)", "K.new(a: 1, b: 2, c: 3)", "K.new(a: 1, z: 3)", "K.new(a: 1, b: 2, z: 3, y: 4)", "(h = {b: 1, a: 2}; K.new(**h))", "K.new(**{})", "K.new(p(1), p(2))", "K.new(b: p(1), a: p(2))"].freeze
  OTHERS = ["1", "nil", "[1, 2]", "{a: 1}", ":a", "\"b\"", "K.new(1, 2)", "L.new(1, 2)", "K.new(1.0, 2)"].freeze
  USES = ["x", "x.a", "x.b", "x.to_h", "x.members", "K.members", "L.members", "x == y", "x != y", "x.eql?(y)", "x.hash == y.hash", "x.equal?(x)", "[x].include?(y)", "[x, y].uniq.size", "{x => 1}[y]", "x.to_h { |k, v| [v, k] }", "x.with(a: 5)", "x.with(b: y)", "x.with(c: 5)", "x.with(z: 5)", "x.with(a: 1, b: nil)", "(h = {a: 8}; x.with(**h))",
          "x.frozen?", "\"\#{x}\"", "x.to_s", "x.inspect", "puts x", "print x, \"\\n\"", "[x, [y]]", "{k: x}", "x.class", "x.class == y.class", "x.is_a?(Data)", "x.is_a?(K)", "x.instance_of?(K)", "Data === x", "x.nil?", "x.a = 1", "x[0]", "x.to_a", "x.each { |v| p v }", "x.size",
          "case x\n when Data then :s\n else :o\n end", "case x\n in [a, b] then [b, a]\n else :no\n end", "case x\n in {a: Integer => n} then n\n else :no\n end", "case x\n in {a:, z:} then 1\n else :no\n end", "case x\n in K[a, b] then a\n else :no\n end", "case x\n in K(b:) then b\n else :no\n end",
          "x.sum2", "x.seen", "x.keep", "x.grow(3)", "x.again", "K.make(4)", "K.keys(4)", "K.lone(4)", "L.make(4)", "L.lone(4)", "x < y", "[x, y].min", "[x, y].sort.first", "x.zork", "x.a(1)", "x.respond_to?(:a)", "x.respond_to?(:a=)", "x.sort_by { |v| v }", "k = K; k.new(a: 1, b: 2)", "k = L; k.new(3, 4)", "x.a << 1; x", "x.b << x; x", "[x, y].map(&:a)", "x.dup"].freeze

  def initialize(rng)
    @rng = rng
  end

  def pick(xs) = xs[@rng.rand(xs.size)]
  def body(most) = Array.new(@rng.rand(most + 1)) { pick(BODIES) }.uniq { _1[/def (?:self\.)?([^\s(]+)/, 1] }.map { "  #{_1}\n" }.join

  def source
    top = pick([-> { "K = Data.define(:a, :b) do\n#{body(2)}end\n" }, -> { "K = Data.define(:a, :b)\nclass K\n#{body(2)}end\n" }, -> { "class K < Data.define(:a, :b)\n#{body(2)}end\n" }, -> { "Z = Data.define(:a, :b)\nclass K < Z\n#{body(2)}end\n" }, -> { "K = Data.define(:a, :b) do\n#{body(1)}end\nclass K\n#{body(1)}end\n" }]).call
    top += pick(["L = Data.define(:a, :b)\n", "class L < K; end\n", "class L < K\n#{body(1)}end\n", "class L < K\n  def b = [super]\nend\n"])
    top + Array.new(3) do
      x, y = pick(VALUES), pick(VALUES + OTHERS)
      "begin\n x = #{x}\n y = #{y}\n #{result(pick(USES))}\nrescue NoMethodError, NameError, TypeError, ArgumentError, IndexError, FrozenError => e\n puts e.class.to_s\n#{" puts e.message\n" if pick([true, false])}end\n"
    end.join
  end

  def result(use) = StructBaseProgram.instance_method(:result).bind_call(StructBaseProgram.new(@rng), use)
end

# 書き換えた後の出力 after が、前と同じか、意味論が止まる所まで同じか
def same?(before, after, status)
  return before == after if status == 0
  return before.start_with?(after) if status == 3

  false
end

# 後が、意味論が値を定めないオブジェクトの番地を出すところまで
def until_address(text) = text.lines.take_while { |l| !l.match?(/#<\w+:0x/) }.join

KINDS = { "struct" => [StructBaseProgram, :structs, "class Struct__sr_base"], "data" => [DataBaseProgram, :records, "class Data__sr_base"] }.freeze

def check(kind, seed, count)
  maker, way, mark = KINDS.fetch(kind)
  rng = Random.new(seed)
  changed = 0
  count.times do |i|
    source = maker.new(rng).source
    next unless Prism.parse(source).success?

    rewritten = SourceRewrite.public_send(way, source)
    next if rewritten == source || !rewritten.include?(mark)

    before, status = output(source)
    next unless status == 0

    changed += 1
    after, status = output(rewritten)
    next if same?(before, after, status)

    short = until_address(after)
    next if short != after && before.start_with?(short)

    puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
    abort "struct-base-check: #{kind} の #{i} 本目で違う出力になりました（--kind #{kind} --seed #{seed}）"
  end
  abort "struct-base-check: 比べられたものが少なすぎます（#{kind}、#{changed} 本）" if changed < count / 10
  puts "struct-base-check: #{kind} を #{count} 本作り、書き換えて動かせた #{changed} 本は、対象外で止まるまで全部同じ"
end

opts[:kinds].each { |kind| check(kind, opts[:seed], opts[:count]) }
