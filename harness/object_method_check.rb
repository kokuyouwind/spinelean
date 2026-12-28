# frozen_string_literal: true

# オブジェクトが Object から継ぐメソッドのランダムな差分テスト（docs/decisions/2026-12-28-object-methods.md）。
#
# ファイルのクラス・Struct・Data のオブジェクトに、`to_s`・`inspect`・`eql?`・`===`・`<=>`・`dup`・`clone`・`values_at` などと、include した Enumerable の
# メソッドを呼ぶ。番地を含む文字列（`#<C:0x…>`）は、番地を消すか、番地によらない形で使う。トップレベルの def と同じ名前の呼び出しの
# 例外の文、`puts` が中身の to_s・inspect を呼ぶ順、クラスの名前の同一性も試す。
#
#   harness/object_method_check.rb [--seed N] [--count N]

require_relative "random_compare"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/object_method_check.rb [--seed N] [--count N]"
  end
end

class ObjectMethodProgram
  CLASSES = {
    "Plain" => ["class Plain; def initialize(x = 1) = @x = x; attr_accessor :x; end", ["Plain.new", "Plain.new(nil)", "Plain.new([1, \"a\"])", "Plain.new({ k: 2 })", "Plain.new(Bare.new)"]],
    "Bare" => ["class Bare; end", ["Bare.new"]],
    "Child" => ["class Child < Plain; def initialize = (super(3); @y = :z); end", ["Child.new"]],
    "Inner" => ["class Outer; end; class Outer::Inner; def initialize = @v = 2.5; end", ["Outer::Inner.new"]],
    "Named" => ["class Named; def to_s = \"named\"; end", ["Named.new"]],
    "Shown" => ["class Shown; def initialize = @a = 1; def inspect = \"shown\"; end", ["Shown.new"]],
    "Odd" => ["class Odd; def to_s = nil; end", ["Odd.new"]],
    "Picked" => ["class Picked; def initialize = (@a = 1; @b = 2); private def instance_variables_to_inspect = [:@b]; end", ["Picked.new"]],
    "Pair" => ["Pair = Struct.new(:left, :right)", ["Pair.new(1, 2)", "Pair.new(1.0, 2)", "Pair.new([1], nil)", "Pair.new(Bare.new, 1)"]],
    "Point" => ["Point = Data.define(:a, :b)", ["Point.new(a: 1, b: 2)", "Point.new(a: 1.0, b: 2)", "Point.new(a: \"s\", b: nil)"]],
    "Walked" => ["class Walked; include Enumerable; def initialize(*xs) = @xs = xs; def each; @xs.each { |x| yield x }; self; end; end", ["Walked.new(3, 1, 2)", "Walked.new(\"b\", :a, nil, 1)", "Walked.new", "Walked.new([1, 2], [3, 4])"]]
  }.freeze
  MASKED = ['v.to_s.sub(/0x\h+/, "X")', 'v.inspect.gsub(/0x\h+/, "X")', '"#{v}".gsub(/0x\h+/, "X")', "[v].inspect.gsub(/0x\\h+/, \"X\")", "v.to_s.size", "v.to_s == v.to_s", "v.to_s.start_with?(\"#<\")",
            "v.to_s == w.to_s", "v.to_s.frozen?", "v.inspect == v.to_s", "v.to_s.empty?"].freeze
  ASKED = ["v.eql?(v)", "v.eql?(w)", "v === v", "v === w", "v <=> v", "v <=> w", "v == w", "v.equal?(v.dup)", "v.dup.eql?(v)", "v.clone == v", "v.dup.class", "v.is_a?(Object)", "v.instance_variables",
           "v.dup.inspect.gsub(/0x\\h+/, \"X\")", "v.eql?(nil)", "v <=> 1", "nil === v", "v.to_s(1)", "v.inspect(1, 2)", "v.zork", "v.puts(1)", "v.sum", "v.first"].freeze
  TUPLE = ["v.values_at(0)", "v.values_at", "v.values_at(1, -1, 0)", "v.values_at(0..1)", "v.values_at(5)", "v.values_at(1..)", "v.values_at(0.9)", "v.values_at(\"a\")", "v.to_a", "v.dup == v"].freeze
  WALKS = ["v.grep(Integer)", "v.grep_v(Integer)", "v.grep(1..2) { |x| x * 2 }", "v.to_set", "v.to_set.size", "v.cycle.first(4)", "v.cycle(2).to_a", "v.cycle(2) { |x| p x }", "v.each_slice(2).to_a", "v.chunk_while { |a, b| a == b }.to_a",
           "v.minmax_by(&:to_s)", "v.each_entry.to_a", "v.lazy.map { |x| [x] }.first(2)", "v.zip([1, 2])", "v.reduce { |a, b| [a, b] }", "v.sum { |x| 1 }", "v.tally", "v.sort_by(&:to_s)", "v.each_with_index.to_a", "v.include?(1)"].freeze
  TOPS = %w[sum first upcase zork].freeze
  VALUES = ["nil", "true", ":s", "[1]", "{ k: 1 }", "5", "2.5", "\"t\"", "(1..2)"].freeze
  LOUD = ["class Hash; def %s = (puts \"in %s\"; \"H\"); end", "class Array; def %s = (puts \"in %s\"; \"A\"); end"].freeze

  def initialize(rng) = @rng = rng

  def pick(xs) = xs.sample(random: @rng)

  def source
    return loud if @rng.rand(8).zero?

    names = CLASSES.keys.sample(@rng.rand(2..4), random: @rng)
    names |= ["Plain"] if names.include?("Child")
    names |= ["Bare"] if names.intersect?(%w[Plain Pair])
    names.sort_by! { |n| [n == "Bare" ? 0 : 1, CLASSES.keys.index(n)] }
    top = pick([nil, *TOPS])
    lines = Array.new(9) { line(names, top) }
    [("module Mod; end" if lines.any? { _1.include?("Mod") }), "class Names; def zork = 0; end", *names.map { CLASSES.fetch(_1)[0] }, ("def #{top}(*) = nil" if top),
     "def tried\n  p yield\nrescue StandardError => e\n  puts e.class, e.message.gsub(/0x\\h+/, \"X\")\nend", *lines].compact.join("\n") + "\n"
  end

  def line(names, top)
    n = pick(names)
    v = pick(CLASSES.fetch(n)[1])
    w = @rng.rand(3).zero? ? pick(VALUES) : pick(CLASSES.fetch(n)[1])
    case @rng.rand(9)
    when 0 then "puts #{v}, [#{w}, #{v}]"
    when 1 then "p #{v}, #{w}"
    when 2 then "tried { #{pick(VALUES)}.#{top || "zork"} }"
    when 3 then "m = #{k = n == "Inner" ? "Outer::Inner" : @rng.rand(9).zero? ? "Mod" : n}; p m.name.equal?(#{k}.name), m.name.frozen?"
    else
      ask = @rng.rand(3).zero? ? MASKED : n == "Pair" ? TUPLE + ASKED : n == "Walked" ? WALKS + ASKED : ASKED
      "v = #{v}; w = #{w}; tried { #{pick(ask)} }"
    end
  end

  # 組み込みのクラスの to_s・inspect を、出力するものに置き換えたファイル
  def loud
    m = pick(%w[to_s inspect])
    vs = ["1", "[1, 2]", "{ a: 1 }", "[[1], { b: 2 }]", "\"s\"", "nil", "[]", "[{}, 3]"]
    [format(pick(LOUD), m, m), *Array.new(4) { "#{pick(%w[puts puts print])}(#{Array.new(@rng.rand(1..3)) { pick(vs) }.join(", ")})" }, "puts"].join("\n") + "\n"
  end
end

rng = Random.new(seed)
RandomCompare.compare("object-method-check", seed, Array.new(count) { ObjectMethodProgram.new(rng).source })
