# frozen_string_literal: true

# Symbol でない札の catch / throw、例外の `name`、Range の cover?・===・%・step・clamp の、ランダムな差分テスト
# （docs/decisions/2026-12-30-exception-range-rest.md）。
#
#   $CRUBY harness/exception_range_check.rb [--seed N] [--count N] [--jobs N]
#
# 札は同じ文面のもの（同じ文字列、1 と 1.0、2つのオブジェクト）を混ぜて、同一性で選ぶ所を試す。Range は端のないもの、
# 端を含まないもの、種類の違う端を混ぜ、値は `p` で出して例外の文面まで比べる。

require_relative "semantics_compare"

class ExceptionRangeCase
  TAGS = [":a", ":b", "1", "1.0", "nil", "true", "S", "T", "O", "Q", "R", "[1]", "K", "2**70", "1.5"].freeze
  BOUNDS = ["", "1", "4", "-2", "2.5", "0.0", "7"].freeze
  WORDS = ["\"a\"", "\"c\"", "\"ab\"", ""].freeze
  ANY = ["1", "3", "2.5", "3r", "nil", "\"b\"", ":b", "[2]", "0", "-1", "0.0", "(1..2)", "(2...4)", "(1..)", "(..3)", "(2.0..3)", "(\"a\"..\"b\")", "Complex(1, 0)", "Complex(1, 2)", "true"].freeze
  STEPS = ["1", "2", "-1", "0", "0.5", "2.0", "0.0", "1r", "nil", "\"a\"", ":s", "[1]"].freeze

  def initialize(rng) = @rng = rng

  def source
    <<~RUBY
      class K; def to_s = "k"; end
      S = "tag"
      T = "tag"
      O = Object.new
      Q = [1]
      R = Q
      def t
        yield
      rescue UncaughtThrowError => e
        [e.class, (O.equal?(e.tag) ? :o : [e.message, e.tag]), e.value]
      rescue NameError => e
        [e.class, e.name, e.message]
      rescue => e
        [e.class, e.message]
      end
      #{Array.new(4) { pick([:thrown, :named, :range, :range, :sequence]).then { send(_1) } }.join("\n")}
    RUBY
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]

  def thrown
    a, b, c = Array.new(3) { pick(TAGS) }
    v = pick(["", ", 5", ", [1, 2]", ", nil"])
    pick(["p t { catch(#{a}) { catch(#{b}) { throw #{c}#{v} }; :inner } }",
          "p t { catch(#{a}) { |x| throw x#{v} } }",
          "p t { catch(#{a}) { [1, 2].each { |i| throw #{b}, i if i == 2 }; :after } }",
          "p t { throw #{a}#{v} }",
          "p t { catch(#{a}) { begin; throw #{b}#{v}; ensure; p :ensure; end } }",
          "p t { catch { |x| catch(#{a}) { throw x, 3 }; :inner } }"])
  end

  def named
    r = pick(["1", "nil", "\"s\"", "[1]", "Q", "2.5", ":a"])
    m = pick(%w[foo bar? baz! nope])
    pick(["p t { #{r}.#{m} }", "p t { #{r}.send(:#{m}, 1) }", "p t { raise NameError.new(\"m\", :#{m.delete("?!")}) }", "p t { raise NoMethodError, \"m\" }",
          "p t { Lost#{m.delete("?!").capitalize} }", "p t { raise NoMethodError.new(\"m\", :x, [1]) }", "p t { Integer(\"z\") }"])
  end

  def range_test
    pick(["cover?", "===", "include?", "member?"])
  end

  def range
    r = span
    pick(["p t { #{r}.#{range_test}(#{pick(ANY)}) }", "p t { #{pick(%w[3 2.5 "b" 9 -5])}.clamp(#{r}) }",
          "p t { [1, 2.5, \"b\", nil, 9].map { |x| #{r}.cover?(x) } }", "p t { [10, 20, 30, 40][#{r}] }"])
  end

  def sequence
    r = span
    s = pick(STEPS)
    pick(["p t { #{r}.step(#{s}) }", "p t { #{r} % #{s} }", "p t { i = 0; #{r}.step(#{s}) { |x| p x; break :stop if (i += 1) > 3 } }",
          "p t { i = 0; #{pick(%w[1 5 2.5])}.step(#{pick(%w[4 -3 6.5 nil])}, #{s}) { |x| p x; break :stop if (i += 1) > 3 } }",
          "p t { #{r}.step(#{s}).first(2) }", "p t { [(#{r})][0] % #{s} }"])
  end

  def span
    ends = @rng.rand < 0.75 ? BOUNDS : WORDS
    a, b = pick(ends), pick(ends)
    a = b = "nil" if a.empty? && b.empty?
    "(#{a}#{pick(%w[.. ...])}#{b})"
  end
end

if $PROGRAM_NAME == __FILE__
  opts = SemanticsCompare.options(ARGV, seed: 1, count: 150)
  SemanticsCompare.run("exception-range-check", opts) { |rng| ExceptionRangeCase.new(rng).source }
end
