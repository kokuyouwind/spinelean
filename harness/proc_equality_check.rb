# frozen_string_literal: true

# 同じ `proc { }` を2回以上動かして作った Proc の `==`・`eql?` と、`clamp` の端の比べ方の、ランダムな差分テスト
# （docs/decisions/2027-01-02-loop-proc-equality.md）。
#
#   $CRUBY harness/proc_equality_check.rb [--seed N] [--count N] [--jobs N]
#
# `while`・`until`・`for`・`loop`・ブロック・`retry`・`redo`・メソッドを入れ子にし、いろいろな所で Proc を作って配列に集め、
# 総当たりで比べる。同じ呼び出しの中のくり返しで作ったものだけが等しい。

require_relative "semantics_compare"

class ProcEqualityCase
  BODIES = ["1", "x", "i0", "[x, 1]", "x + 1"].freeze
  ENDS = ["3", "2.5", "{ b: 3 }", "{}", "[1]", "\"a\"", ":a", "nil", "true", "false", "-1", "3r", "(1..2)", "Object", "Object.new", "proc { }",
          "Complex(1, 0)", "Complex(1, 2)", "9"].freeze

  def initialize(rng)
    @rng = rng
    @names = 0
  end

  def source
    return clamps if @rng.rand < 0.2

    <<~RUBY
      L = []
      def keep(&b) = L << b
      def twice = [yield, yield]
      def fresh = proc { 1 }
      def run(x)
      #{block(1)}
      end
      x = 0
      i0 = 5
      #{block(0)}
      run(1)
      #{pick(["run(1)", "run(2)", ""])}
      M = L.first(14)
      M.each { |a| p M.map { |b| #{pick(["a == b", "a == b", "a.eql?(b)", "a != b", "[a] == [b]", "[1, a].include?(b)", "{ k: a } == { k: b }"])} } }
      p M.index(M.last), M.count(M[0])
    RUBY
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]

  def clamps
    Array.new(6) do
      "begin; p #{pick(["3", "2.5", "\"s\"", ":s", "-7"])}.clamp(#{pick(ENDS)}, #{pick(ENDS)}); rescue => e; p e.class, e.message[0, 40]; end"
    end.join("\n")
  end

  def make
    b = pick(BODIES).sub("i0", "x")
    pick(["L << proc { #{b} }", "L << lambda { #{b} }", "L << ->(z) { z }", "L << Proc.new { #{b} }", "keep { #{b} }", "L << fresh", "L << proc { |y| y }", "L << proc { }"])
  end

  def block(depth) = Array.new(1 + @rng.rand(2)) { statement(depth) }.join("\n")

  def statement(depth)
    return make if depth > 3 || @rng.rand < 0.25

    v = "v#{@names += 1}"
    inner = block(depth + 1)
    case @rng.rand(10)
    when 0, 1, 2 then "#{v} = 0\nwhile #{v} < 2\n#{v} += 1\n#{inner}\nend"
    when 3 then "#{v} = 0\nuntil #{v} == 2\n#{inner}\n#{v} += 1\nend"
    when 4
      # `in` の右は、外の呼び出しの中で動く
      list = pick(["[1, 2]", "[1, 2]", "(#{make}; [1, 2])", "(#{v}w = 0; while #{v}w < 2; #{v}w += 1; #{make}; end; [1, 2])"])
      "for #{v} in #{list}\n#{inner}\nend"
    when 5 then "2.times { |#{v}|\n#{inner}\n}"
    when 6 then "#{v} = 0\nbegin\n#{v} += 1\n#{inner}\nraise \"again\" if #{v} < 2\nrescue\nretry\nend"
    when 7 then "#{v} = 0\nloop do\n#{inner}\nbreak if (#{v} += 1) == 2\nend"
    when 8 then "twice {\n#{inner}\n1 }"
    else "#{v} = 0\n[1].each {\n#{v} += 1\n#{inner}\nredo if #{v} < 2\n}"
    end
  end
end

if $PROGRAM_NAME == __FILE__
  opts = SemanticsCompare.options(ARGV, seed: 1, count: 150)
  SemanticsCompare.run("proc-equality-check", opts) { |rng| ProcEqualityCase.new(rng).source }
end
