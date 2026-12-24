# frozen_string_literal: true

# `Array#pack` と数の書式の `String#unpack` を spinelean の Ruby で書いた定義（harness/library_sources/pack.rb）のランダムな差分テスト
# （docs/decisions/2026-12-24-array-pack.md）。
#
#   $CRUBY harness/pack_check.rb [--seed N] [--count N] [--jobs N]
#
# まず、定義をそのまま CRuby で動かして、組み込みの pack・unpack と COUNT×100 回比べる（値・エンコーディング・例外）。
# 次に、同じ形の呼び出しを並べたプログラムを COUNT 本作り、CRuby と意味論の出力を比べる。

require_relative "semantics_compare"
load File.join(__dir__, "library_sources", "pack.rb")

def __sr_out_of_model(message) = throw(:out_of_model, :out_of_model)

class PackCase
  DIRECTIVES = "CcSsLlQqJjIiNnVvUwDdFfEeGgAaZBbHhmMux@X#%y "
  NUMBERS = ["0", "1", "-1", "200", "300", "65535", "2**31", "2**32 + 5", "2**63", "2**70", "-2**65", "233", "0x3042", "0xd800", "0x110000", "1.5", "-2.7", "0.1", "0.0", "-0.0", "1e40", "-1e40",
             "1e-45", "1e-46", "1.4e-45", "2.1e-45", "5e-324", "1e-310", "16777217.0", "16777219.0", "3.4028235677973366e38", "1.17549435e-38", "Float::INFINITY", "3r", "Rational(1, 3)", "nil", "true",
             "false", ":a", "[1]", "{}"].freeze
  TEXTS = ['""', '"a"', '"abc"', '"10110"', '"4a4"', '"xyz!"', '"é\n"', '"a=b \n"', '"t\t"', '" x \n y"', '"ab" * 50', '"0123456789" * 12', '"\xFF\x00".b', '"héllo あ"', "nil"].freeze
  UNPACKS = %w[Q Q< Q> q q> J j d D E G e f g F].freeze
  BYTES = ['"\x01\x02\x03\x04\x05\x06\x07\x08"', '"abcdefghijklmnopqrstuvwxyz"', '"\xFF" * 16', '"\x00\x00\xC0\x7F\x00\x00\x80\xFF".b', '"\x3F\xF8\x00\x00\x00\x00\x00\x00"', '"abc"', '""', '"\x01\x00\x00\x80\x80\x00\x00\x01" * 3'].freeze

  def initialize(rng) = @rng = rng

  def pick(list) = list[@rng.rand(list.size)]

  # [書式のリテラル, 要素の並び]
  def pack
    format = +""
    values = []
    (1 + @rng.rand(4)).times do
      c = pick(DIRECTIVES)
      format << c
      format << pick("_!<>") if @rng.rand < 0.15 && ("sSiIlLqQjJ".include?(c) || @rng.rand < 0.1)
      format << (@rng.rand < 0.2 ? "*" : @rng.rand(12).to_s) if @rng.rand < 0.4
      format << "\n" if c == "#" && @rng.rand < 0.8
      @rng.rand(4).times { values << ("AaZBbHhmMu".include?(c) && @rng.rand < 0.95 ? pick(TEXTS) : pick(NUMBERS)) }
    end
    [format.inspect, "[#{values.join(", ")}]"]
  end

  def unpack = [pick(BYTES), Array.new(1 + @rng.rand(2)) { "#{pick(UNPACKS)}#{pick(["", "", "*", "2", "0"])}" }.join.inspect]

  def line
    if @rng.rand < 0.7
      format, values = pack
      if @rng.rand < 0.25
        buffer = pick(['+"ab"', '+""', '+"\\xFF".b', '"ab".b', '"ab".freeze', "nil", "5", '+"é"'])
        return "b = #{buffer}; begin; r = #{values}.pack(#{format}, buffer: b); p r.b, r.equal?(b), (b.nil? ? r : b).encoding == Encoding::BINARY; rescue ArgumentError, TypeError, RangeError, FrozenError => err; puts err.class, err.message; p b; end"
      end
      "begin; r = #{values}.pack(#{format}); p r.b; rescue ArgumentError, TypeError, RangeError => err; puts err.class, err.message; end"
    else
      bytes, format = unpack
      "p (#{bytes}).#{pick(%w[unpack unpack1])}(#{format})"
    end
  end

  def source = "#{Array.new(3) { line }.join("\n")}\n"
end

def packed
  r = yield
  r.is_a?(String) ? [r.encoding == Encoding::US_ASCII ? Encoding::UTF_8 : r.encoding, r.bytes] : [r.class, r.inspect]
rescue ArgumentError, TypeError, RangeError => e
  [e.class, e.message]
end

opts = SemanticsCompare.options(ARGV, seed: 23, count: 200)
cases = PackCase.new(Random.new(opts[:seed]))
out = 0
(opts[:count] * 100).times do |i|
  if i % 4 == 3
    bytes, format = cases.unpack.map { eval(_1) }
    one = i % 8 == 3
    before = packed { one ? bytes.unpack1(format) : bytes.unpack(format) }
    after = catch(:out_of_model) { packed { __sr_unpack(bytes, format, one) } }
  else
    format, values = cases.pack.map { eval(_1) }
    before = packed { values.pack(format) }
    after = catch(:out_of_model) { packed { __sr_pack(values, format) } }
  end
  next out += 1 if after == :out_of_model

  abort "pack-check: #{(bytes || values).inspect} と #{format.inspect} で違う（--seed #{opts[:seed]}）\nCRuby #{before}\n定義  #{after}" unless before == after
end
puts "pack-check: 定義と CRuby を #{opts[:count] * 100} 回比べて全部同じ（対象外の #{out} 回を除く）"
SemanticsCompare.run("pack-check", opts) { |rng| PackCase.new(rng).source }
