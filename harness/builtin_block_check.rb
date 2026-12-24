# frozen_string_literal: true

# ブロックを取る組み込みのメソッド・値にしたクラスの `k.new { … }`・`Class.new { … }` の書き換えの、ランダムな差分テスト
# （docs/decisions/2026-12-24-builtin-blocks.md）。
#
#   $CRUBY harness/builtin_block_check.rb [--seed N] [--count N] [--jobs N]
#
# 初めに、ブロックを外してよいとしたメソッド（UnusedBlockPass::NAMES）が、組み込みのどのクラスでもブロックを呼ばないことを CRuby で確かめる。
# 次に、ブロックの中で値を表示し、break・next・return・例外で抜けるプログラムを作り、CRuby と意味論の出力を比べる。

require "set"
require_relative "semantics_compare"

# 組み込みのいろいろな値と引数で呼んで、ブロックを呼んだメソッドがあれば止まる
module IgnoredBlocks
  VALUES = -> { [+"abc", +"", [1, 2, 3], [], [[1, 2], [3, 4]], { a: 1 }, {}, 3, 2**70, 2.5, :ab, 1..4, nil, true, 2r, 1i, Set[1], "abc".match(/b/), /b/, 1.step(5, 2), [1, 2].each, [1, 2].lazy, Struct.new(:a).new(1), Comparable, String] }
  ARGUMENTS = [[], [1], [2, 1], ["b"], ["b", "c"], [:a], [:a, 5], [nil], [[1]], [[1], [2]], [{ a: 2 }], [1..2], [/b/], [/b/, "x"], [:a, 1, 2], [Set[1]], [1, 2, 3], ["c", 5], [5, "-"], [0], [-1], [String]].freeze

  module_function

  def check
    tried = Hash.new(0)
    SourceRewrite::UnusedBlockPass::NAMES.each do |m|
      VALUES.call.each_index do |i|
        next unless VALUES.call[i].respond_to?(m)

        ARGUMENTS.each { |a| tried[m] += 1 if quiet?(VALUES.call[i], m, a) }
      end
    end
    missed = SourceRewrite::UnusedBlockPass::NAMES - tried.keys
    abort "builtin-block-check: 1度も呼べなかった名前 #{missed.inspect}" unless missed.empty?
    puts "builtin-block-check: ブロックを外す #{tried.size} 個の名前は、#{tried.values.sum} 通りの呼び出しで1度もブロックを呼ばない"
  end

  # 例外で終わったら false
  def quiet?(value, name, args)
    verbose, $VERBOSE = $VERBOSE, nil
    value.public_send(name, *args) { |*| abort "builtin-block-check: #{value.class}##{name} がブロックを呼びました（引数 #{args.inspect}）" }
    true
  rescue StandardError, NotImplementedError
    false
  ensure
    $VERBOSE = verbose
  end
end

class BuiltinBlockCase
  HEAD = <<~RUBY
    def note(x)
      print "<", x.inspect, ">"
      x
    end

    def try
      p yield
    rescue ArgumentError, TypeError, NoMethodError, FrozenError, RuntimeError, IndexError, NameError => e
      puts "\#{e.class}: \#{e.message}"
    end

  RUBY

  def initialize(rng) = @rng = rng

  def source = HEAD + pick(%i[ignored merges slices sends news anonymous helpers].map { method(_1) }).call

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def many(n) = Array.new(n) { yield }.join("\n") + "\n"

  # ブロックの本体。値を表示してから、いろいろな抜け方をする
  def body(value)
    pick([value, value, "note(#{value})", "note(1); #{value}", "next #{value}", "break #{value}", "break", "raise \"boom\"", "next if $n.even?; #{value}"])
  end

  def ignored
    calls = ["a.push(note(4))", "a.pop", "a.pop(2)", "a.shift", "a.at(1)", "a.slice(0, 2)", "a.first(2)", "a.last", "a.unshift(0)", "a.concat([7])", "a.flatten", "a.take(1)", "a.reverse",
             "a.delete_at(0)", "a.join(\"-\")", "a.include?(2)", "a.size", "h.store(:k, note(1))", "h.key?(:a)", "h.keys", "h.replace({ z: 1 })", "h.merge", "h.merge({})", "h.update", "s.upcase",
             "s.center(9)", "s.strip", "s.start_with?(\"a\")", "s.casecmp?(\"ABC\")", "s.capitalize", "s.swapcase!", "s.lstrip", "n&.pop", "n&.upcase", "n.upcase", "a.rotate(1)", "a.values_at(0, 5)"]
    <<~RUBY
      $n = #{@rng.rand(5)}
      def pass(a, h, s, n, &b)
        try { #{pick(calls).then { |c| c.end_with?(")") ? "#{c[0..-2]}#{", " unless c.end_with?("()")}&b)" : "#{c}(&b)" }} }
      end
      def go(a, h, s, n)
        #{many(4) { "try { #{pick(calls)} { |x| #{body("x")} } }" }}
        p a, h, s
      end
      go([1, 2, 3], { a: 1 }, +"abc ", nil)
      go([[1, [2]], nil], { "b" => 2 }, +"", nil)
      pass([1, 2], { a: 1 }, +"ab", nil) { |x| note(x) }
      pass([1, 2], { a: 1 }, +"ab", nil)
    RUBY
  end

  def merges
    hash = -> { "{ #{%w[a b c d].select { chance(0.6) }.map { |k| "#{k}: #{@rng.rand(9)}" }.join(", ")} }" }
    ps = -> { pick(["|k, x, y|", "|_, x, y|", "|k, x, y|"]) }
    args = -> { pick([hash.call, "o", "*os", "o, *os", "*[]", "a: 1, z: 2", "note(o), note(#{hash.call})", "3"]) }
    same = chance(0.3) ? "p h.equal?(o), h.update(o) { |_, x, y| x }.equal?(h)\n" : ""
    <<~RUBY
      $n = #{@rng.rand(5)}
      def go(h, o, os)
        #{many(3) { "try { h#{"&" if chance(0.15)}.#{pick(%w[merge merge! update])}(#{args.call}) { #{ps.call} #{body(pick(["x + y", "[x, y]", "y"]))} } }" }}
        p h, o, os
      end
      go(#{hash.call}, #{hash.call}, [#{hash.call}, #{hash.call}])
      go(#{hash.call}#{".freeze" if chance(0.4)}, #{hash.call}, [])
      h = #{hash.call}
      o = #{hash.call}
      #{same}
    RUBY
  end

  def slices
    test = -> { pick(["x > 2", "x.even?", "note(x) > 3", "note(x).odd?", "next true if x == 2; x == 4", "x % 3 == 0", "nil"]) }
    from = -> { pick(["[1, 2, 3, 4, 5]", "(1..6)", "[]", "[3]", "xs", "xs.each", "{ 2 => 1 }.keys", "(1..)"]) }
    make = lambda do
      f = from.call
      m = pick(%w[slice_before slice_after])
      # 終わりのない範囲は、必ず区切れる条件だけ
      how = f == "(1..)" ? pick([" { |x| x % 3 == 0 }", " { |x| note(x).even? }", "(&:even?)", "(Integer)"]) : pick([" { |x| #{test.call} }", " { |x| #{test.call} }", "(2)", "(3..4)", "(&:even?)", "(Integer)"])
      ends = f == "(1..)" ? ["first(2)", "take(3)", "each { |r| p r; break if r.include?(7) }", "find { |r| r.include?(9) }"] : ["to_a", "map(&:size)", "map { |r| note(r.sum) }", "first(2)", "each_with_index.to_a", "each { |r| p r }", "count", "to_a", "select { |r| r.size > 1 }", "each { |r| break r }"]
      "#{f}.#{m}#{how}.#{pick(ends)}"
    end
    produce = -> { "Enumerator.produce(#{pick(["1", "note(1)", "[0, 1]"]).tap { @start = _1 }}) { #{@start.start_with?("[") ? "|a, b| [b, a + b]" : pick(["|x| x * 2", "|x| note(x) + 1", "|x| raise StopIteration if x > 3; x + 1"])} }.#{pick(["first(4)", "take(3)", "take_while { |v| v.is_a?(Array) ? v[0] < 9 : v < 9 }", "each { |v| p v; break if v.is_a?(Array) || v > 6 }"])}" }
    <<~RUBY
      xs = [1, 4, 2, 6]
      n = nil
      #{many(3) { "try { #{make.call} }" }}
      #{many(2) { chance(0.7) ? "e = #{pick(["xs", "(1..5)"])}.slice_#{pick(%w[before after])} { |x| x.even? }\np e.to_a\nxs << 8\np e.map(&:sum), e.first" : "p xs&.chunk_while { |a, b| b > a }.to_a, n&.slice_when { |a, b| b > a }" }}
      try { #{produce.call} }
    RUBY
  end

  def sends
    calls = ["[3, 1, 2].SEND(:sort_by) { |x| #{body("-x")} }", "[1, 2].SEND(:each_with_object, []) { |x, a| a << x }", "[4, 5].SEND(:max, 1) { |a, b| a <=> b }", "b.SEND(:twice) { |x| #{body("x")} }",
             "b.SEND(:twice, 1) { |x| x }", "[7, 8].SEND(:then) { |a, b| [b, a] }", "5.SEND(:tap) { |x| #{body("x")} }", "[1, 2, 3].SEND(\"select\") { |x| x > 1 }",
             "c.SEND(:initialize, 3) { |i| i * i }", "[1, 2, 3].SEND(:each_slice, 2) { |x| p x }", "3.SEND(:times) { |i| #{body("i")} }", "[1, 2].SEND(:tally)"]
    <<~RUBY
      $n = #{@rng.rand(5)}
      class Box
        def initialize(v) = @v = v
        def twice = [(yield @v), (yield @v)]
      end
      b = Box.new(#{@rng.rand(5)})
      c = [9]
      #{many(4) { "try { #{pick(calls).sub("SEND", pick(%w[send send __send__ public_send]))} }".then { |s| s.include?("public_send(:init") ? s.sub("public_send", "send") : s } }}
      p c
    RUBY
  end

  def news
    kept = chance(0.5)
    ks = pick(["[A, B, C]", "[A, C]", "[B, Array]", "[A, Hash, C]", "[Proc, B]", "[D, A]", "[K, A]"])
    blk = -> { pick(["|x| #{body("x")}", "|x, y| [x, y]", ""]) }
    <<~RUBY
      $n = #{@rng.rand(5)}
      class A
        attr_reader :v
        def initialize(x = 2) = @v = block_given? ? yield(x) : [:none, x]
        def show = [:a, v]
        def again = self.class.new(5) { |x| #{body("x + 1")} }
        def self.made = new { |x| x * 3 }
      end
      class B < A
        #{pick(["def show = [:b, v]", "def initialize(x = 1)\n    super(x) { |y| y + 100 }\n    note(:b)\n  end", "def initialize(x = 1, &b)\n    super\n    @b = b\n  end"])}
      end
      class C
        def initialize(#{kept ? "x = 0, &b" : "x = 0"}) = @b = #{kept ? "b" : "x"}
        def show = #{kept ? "@b ? @b.call(4) : :none" : "[@b]"}
      end
      class D
        def show = :d
      end
      K = Array
      def shown(o) = o.is_a?(Array) ? o : o.is_a?(Proc) ? o.call(3) : o.is_a?(Hash) ? o[:zz] : o.is_a?(A) || o.is_a?(C) || o.is_a?(D) ? o.show : [:other, o]
      #{many(3) { "#{ks}.each { |k| try { shown(k.new#{pick(["", "", "(2)"])} { #{blk.call} }) } }" }}
      #{many(2) { "try { shown(#{pick(%w[A.new B.new C.new(7) A.made B.made])}#{" { |x| #{body("x")} }" if chance(0.3)}) }".gsub(/(\.made) \{.*\}\)/, "\\1)") }}
      try { shown(A.new.again) }
      try { shown(B.new.again) }
    RUBY
  end

  def anonymous
    body = "def initialize(x = 1) = @x = x\n  attr_reader :x\n  def hi = [#{pick(["super", "x", ":hi"])}, x]\n  def self.make = new(note(4))#{"\n  include Loud" if chance(0.5)}#{"\n  Z.push(1)" if chance(0.3)}"
    up = chance(0.7) ? "(Base)" : ""
    body = body.sub("super", "x") if up.empty?
    use = lambda do |k|
      pick(["#{k}.new.hi", "#{k}.new(note(3)).x", "#{%w[K k].include?(k) ? "#{k}.make" : "#{k}.new"}.hi", "#{k}.new.is_a?(Base)", "#{k}.new.loud", "#{k} == #{k}", "K.new.is_a?(#{k == "k" ? "Base" : k})", "#{k}.superclass == Base", "#{k}.new.tag"])
    end
    <<~RUBY
      Z = []
      class Base
        T = 9
        def hi = :base
        def tag = T
      end
      T = 5
      module Loud
        def loud = :loud
      end
      K = Class.new#{up} do
        #{body}
      end
      k = Class.new#{up} { #{body.gsub("\n", ";")}; def tag = #{chance(0.1) ? "T" : ":k"} }
      def factory
        Class.new(Base) { def hi = [:made, super] }
      end
      Q = Class.new(#{error = chance(0.4) ? "StandardError" : pick(["Base", "K"])})
      #{many(5) { "try { #{use.call(pick(error == "StandardError" ? %w[K k] : %w[K k K k Q]))} }" }}
      #{"try { factory.new.hi }" if chance(0.7)}
      try { Class.new(Base) { def hi = 7 }.new.hi }
      begin
        raise #{error == "StandardError" ? "Q" : "TypeError"}, "no"
      rescue TypeError, StandardError => e
        puts e.message
      end
      p Z
    RUBY
  end

  def helpers
    calls = ["1.then { |x| #{body("x")} }", "[1, 2].tap { |a, b| #{body("a")} }", "n&.then { |x| x }", "(1..7).%(3) { |x| #{body("x")} }", "r.%(2) { |x| p x }", "\"%d\".%(3) { |x| x }", "n&.%(2) { |x| x }",
             "h.fetch(note(:a), note(:z)) { |k| #{body("k")} }", "h.fetch(:q, note(1)) { |k| #{body("k")} }", "h&.fetch(:q) { |k| #{body("k")} }", "[5].fetch(3) { |i| #{body("i")} }",
             "[1, 2].product([3]) { |x| p x }", "[1, 2].product(*[[3], [4, 5]]) { |x| p x }", "[1].product { |x| p x }", "C.class_eval { |k| #{body("[1, 2].size")} }", "C.module_eval { C.new.v }",
             "Missing.make(note(1)) { |x| x }", "MISSING.new { }"]
    <<~RUBY
      $n = #{@rng.rand(5)}
      class C
        def v = 6
      end
      h = { a: 1 }
      r = 1..5
      n = nil
      #{many(5) { "try { #{pick(calls)} }" }}
    RUBY
  end
end

if $PROGRAM_NAME == __FILE__
  opts = SemanticsCompare.options(ARGV, seed: 1, count: 350)
  IgnoredBlocks.check
  SemanticsCompare.run("builtin-block-check", opts) { |rng| BuiltinBlockCase.new(rng).source }
end
