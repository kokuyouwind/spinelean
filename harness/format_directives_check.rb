# frozen_string_literal: true

# 意味論の `format` が持たない書式と値を spinelean の Ruby で書いた定義（harness/library_sources/format.rb）のランダムな差分テスト
# （docs/decisions/2026-12-25-format-directives.md）。
#
#   $CRUBY harness/format_directives_check.rb [--seed N] [--count N] [--jobs N]
#
# まず、定義をそのまま CRuby で動かして、組み込みの format と COUNT×200 回比べる（値と例外）。
# 次に、`format`・`sprintf`・`printf`・`%` の呼び出しを並べたプログラムを COUNT 本作り、CRuby と意味論の出力を比べる。

require_relative "semantics_compare"
load File.join(__dir__, "library_sources", "format.rb")

def __sr_out_of_model(message) = throw(:out_of_model, :out_of_model)

class FormatCase
  EDGES = ["0.0", "-0.0", "Float::INFINITY", "-Float::INFINITY", "Float::NAN", "5e-324", "Float::MAX", "Float::MIN", "1.5", "2.5", "0.5"].freeze
  OTHERS = ['"12"', '"0x1f"', '"abc"', '"é"', '"1.5"', '""', '" 7 "', "nil", "true", "false", ":a", "[1]", "[]", "{ a: 1 }", "65", "2**40", "3r", "-7/2r"].freeze
  # 書式をわざと壊すための部品
  PIECES = ["%", "%", "%", "1$", "2$", "*", "*1$", ".", "5", "0", "-", "<a>", "{a}", "<b>", "{zz", "s", "d", "c", "é", "\n", "z", "f", "%s", "%d"].freeze

  def initialize(rng) = @rng = rng

  def pick(list) = list[@rng.rand(list.size)]

  def integer
    case @rng.rand(5)
    when 0 then @rng.rand(-20..20)
    when 1 then pick([0, 1, -1, 255, -255, 2**63, -2**63, -2**64, 16, -16, -8, -256])
    when 2 then @rng.rand(-2**80..2**80)
    else @rng.rand(-5000..5000)
    end.to_s
  end

  # 丸めの境目に近い値と、桁の多い値・小さい値を多めにする
  def float
    x = case @rng.rand(7)
        when 0 then [@rng.rand(2**64)].pack("Q").unpack1("d")
        when 1 then @rng.rand(-1000..1000) / 8.0
        when 2, 3 then ((@rng.rand(-10**6..10**6) * 10 + 5).to_f / 10**@rng.rand(1..9)).then { |v| pick([v, v.next_float, v.prev_float]) }
        when 4 then 10.0**@rng.rand(-307..308)
        when 5 then return pick(EDGES)
        else @rng.rand * 10**@rng.rand(-5..9)
        end
    x.finite? ? x.to_s : "Float::NAN"
  end

  def any = [integer, float, pick(OTHERS)][@rng.rand(3)]

  def flags = Array.new(@rng.rand(3)) { pick("#+- 0".chars) }.join

  # [書式のリテラル, 引数のリテラルの並び]
  def call
    f, as = case @rng.rand(10)
            when 0, 1 then ["%#{flags}#{size(25)}#{precision}#{pick("diuxXobB".chars)}", [integer]]
            when 2..5 then ["%#{flags}#{size(25)}#{precision}#{pick("feEgGaA".chars)}", [@rng.rand < 0.1 ? integer : float]]
            when 6, 7
              f = "%#{flags}#{pick(["", "5", "*"])}#{pick(["", ".3", ".*"])}#{pick("cspdxf".chars)}"
              [f, Array.new(f.count("*")) { @rng.rand(-9..9).to_s } + [any]]
            else [Array.new(@rng.rand(1..8)) { pick(PIECES) }.join, @rng.rand < 0.3 ? ["{ a: #{any} }"] : Array.new(@rng.rand(4)) { any }]
            end
    [f.inspect, as]
  end

  def size(most) = @rng.rand < 0.5 ? "" : @rng.rand(1..most).to_s

  def precision = @rng.rand < 0.5 ? "" : ".#{@rng.rand(@rng.rand(4) == 0 ? 40 : 18)}"

  def line
    f, as = call
    text = case @rng.rand(5)
           when 0 then "p #{f} % [#{as.join(", ")}]"
           when 1 then "printf(#{[f, *as].join(", ")}); puts"
           when 2 then "xs = [#{as.join(", ")}]; p sprintf(#{f}, *xs)"
           when 3 then "f = #{f}; p format(#{["f", *as].join(", ")})"
           else "p format(#{[f, *as].join(", ")})"
           end
    "begin; #{text}; rescue ArgumentError, TypeError, KeyError, RangeError => err; puts err.class, err.message; end"
  end

  def source = "#{Array.new(3) { line }.join("\n")}\n"
end

def formatted
  yield
rescue ArgumentError, TypeError, KeyError, RangeError => e
  [e.class, e.message]
end

opts = SemanticsCompare.options(ARGV, seed: 5, count: 200)
$VERBOSE = nil
cases = FormatCase.new(Random.new(opts[:seed]))
out = 0
(opts[:count] * 200).times do
  f, as = cases.call.then { |s, xs| [eval(s), xs.map { |x| eval(x) }] }
  before = formatted { format(f, *as) }
  after = catch(:out_of_model) { formatted { __sr_format(f, as) } }
  next out += 1 if after == :out_of_model

  abort "format-directives-check: #{f.inspect} と #{as.inspect} で違う（--seed #{opts[:seed]}）\nCRuby #{before.inspect}\n定義  #{after.inspect}" unless before == after
end
puts "format-directives-check: 定義と CRuby を #{opts[:count] * 200} 回比べて全部同じ（対象外の #{out} 回を除く）"
SemanticsCompare.run("format-directives-check", opts) { |rng| FormatCase.new(rng).source }
