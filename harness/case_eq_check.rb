# frozen_string_literal: true

# 自作の `===` の書き換え（harness/source_rewrite_case_eq.rb）で、値・評価の順・例外が変わらないかのランダムな差分テスト
# （docs/decisions/2026-12-24-array-pack.md）。
#
#   $CRUBY harness/case_eq_check.rb [--seed N] [--count N] [--jobs N]
#
# インスタンスとクラス・モジュールの `===`（呼ばれるたびに出力する）と、`case … when`・`case … in`・`p === v`・`any?(p)`・`grep(p)` を並べた
# プログラムを作り、CRuby の出力と意味論の出力を比べる。`case … in` の呼び出しは AST を作るときに決まるので、書き換えの前後ではなく意味論と比べる。

require_relative "semantics_compare"

class CaseEqProgram
  HEAD = <<~'RUBY'
    class Plain
      attr_reader :n
      def initialize(n) = @n = n
      def inspect = "Plain#{@n}"
    end
    class Same < Plain
      def ==(o) = o.is_a?(Same) && o.n == n
      def inspect = "Same#{n}"
    end
    class Over
      def initialize(n) = @n = n
      def ===(x)
        puts "Over#{@n} === #{x.inspect}"
        x.is_a?(Integer) && x > @n
      end
      def inspect = "Over#{@n}"
    end
    class Under < Over
      def inspect = "Under#{@n}"
    end
    class Never < Over
      def ===(x) = nil
    end
    class Kind
      def self.===(x)
        puts "Kind === #{x.inspect}"
        x.is_a?(Array) ? :yes : x == 2
      end
    end
    class Child < Kind; end
    module Odd
      def self.===(x) = x.is_a?(Integer) && x.odd?
    end
    def note(x) = (puts "note #{x.inspect}"; x)
    KEEP = Over.new(1)
    a = Plain.new(1)
    b = Same.new(2)
    c = Over.new(2)
    d = nil
  RUBY
  VALUES = ["0", "1", "2", "3", "7", "nil", "\"a\"", ":s", "[1, 2]", "[3]", "a", "b", "c", "Same.new(2)", "Plain.new(1)", "1.5", "[]", "note(3)", "[[1, 2, 3], 2]", "{ k: 2 }", "[7, :s, 2]"].freeze
  WHENS = ["a", "b", "c", "KEEP", "Over.new(0)", "Under.new(1)", "Never.new(0)", "Kind", "Child", "Odd", "Integer", "Plain", "String", "1", "nil", "\"a\"", ":s", "note(c)", "1..2", "Same.new(2)", "d", "[1, 2]", "note(b)"].freeze
  INS = ["Kind", "Odd", "Child", "KEEP", "^c", "^a", "^b", "Integer", "nil", "1", "String | Odd", "Kind | KEEP", "[Odd, *]", "[*, KEEP, *]", "[*, Kind, *r]", "Kind[x, y]", "Kind[x]", "Odd[x]", "{ k: Kind }", "[[*h, Odd => o, *t], Kind]", "Plain", "Kind => k", "[_, ^b]"].freeze
  ARGUMENTS = ["c", "KEEP", "Kind", "Odd", "Integer", "b", "1", "nil", "note(c)", "1..2"].freeze

  def initialize(rng) = @rng = rng

  def source = "#{HEAD}#{Array.new(4 + @rng.rand(4)) { "begin; #{statement}; rescue NoMatchingPatternError, NoMethodError => err; puts err.class; end" }.join("\n")}\n"

  private

  def pick(list) = list[@rng.rand(list.size)]

  def statement
    v = pick(VALUES)
    case @rng.rand(8)
    when 0, 1, 2 then "p((case #{v}; #{Array.new(1 + @rng.rand(3)) { |i| "when #{Array.new(1 + @rng.rand(2)) { pick(WHENS) }.join(", ")} then #{i};" }.join(" ")} else :no; end))"
    when 3, 4 then "p((case #{v}; #{Array.new(1 + @rng.rand(3)) { |i| "in #{pick(INS)}#{pick(["", "", " if note(true)"])} then #{i};" }.join(" ")}#{pick(["", " else :no;"])} end))"
    when 5 then "p((#{pick(WHENS)}) === #{v})"
    when 6 then "p([#{Array.new(@rng.rand(4)) { pick(VALUES) }.join(", ")}].#{pick(%w[any? all? none? one?])}(#{pick(ARGUMENTS)}))"
    else "p([#{Array.new(@rng.rand(4)) { pick(VALUES) }.join(", ")}].#{pick(%w[grep grep_v])}(#{pick(ARGUMENTS)}))"
    end
  end
end

SemanticsCompare.run("case-eq-check", SemanticsCompare.options(ARGV, seed: 17, count: 200)) { |rng| CaseEqProgram.new(rng).source }
