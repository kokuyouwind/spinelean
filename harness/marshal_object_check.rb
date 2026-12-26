# frozen_string_literal: true

# ふつうのクラス・Struct・Data のオブジェクトを `Marshal.dump`・`Marshal.load` するプログラムの、ランダムな差分テスト
# （docs/decisions/2026-12-25-marshal-objects.md）。
#
#   $CRUBY harness/marshal_object_check.rb [--seed N] [--count N]
#
# - 書いたバイト。同じオブジェクトを2回指す形・自分を指す形・変数の順（initialize・attr_accessor・instance_variable_set）を含む
# - 読み戻した値の中身と、どれが同じオブジェクトか
# - CRuby が書いたバイトと、それを途中で切ったもの・1バイト変えたもの・知らないクラスのもの
#
# CRuby・意味論・Spinel で動かして、出力と終了のしかたが同じかを比べる。

require "optparse"
require_relative "random_compare"

opts = { seed: 1, count: 40 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

# CRuby で読み書きするための、同じ形のクラス。プログラムの文面にも同じものを書く
CLASSES = <<~RUBY
  class Pt
    attr_accessor :a, :b
    def initialize(a, b) = (@a = a; @b = b)
  end
  class Pt3 < Pt
    attr_accessor :c
    def initialize(a, b, c)
      super(a, b)
      @c = c
    end
  end
  class Late
    attr_accessor :a, :b, :c
    def flip = (@c, @a = @a, @c)
    def add(v) = (@b ||= v)
  end
  module Geo
    class Box
      attr_reader :a, :b
      def initialize(a) = (@b = [a]; @a = a)
    end
    Span = Struct.new(:a, :b)
  end
  Pair = Struct.new(:a, :b)
  Kw = Struct.new(:a, :b, keyword_init: true)
  Val = Data.define(:a, :b)
  class Unit; end
RUBY

SHOW = <<~'RUBY'
  def show(x, seen = [])
    at = seen.index { |y| y.equal?(x) }
    return "##{at}" unless at.nil?
    case x
    when Array
      seen.push(x)
      "[" + x.map { |y| show(y, seen) }.join(", ") + "]"
    when Hash
      seen.push(x)
      "{" + x.map { |k, v| show(k, seen) + "=>" + show(v, seen) }.join(", ") + "}/" + show(x.default, seen)
    when Pt3
      seen.push(x)
      "Pt3(" + show(x.a, seen) + ", " + show(x.b, seen) + ", " + show(x.c, seen) + ")"
    when Late
      seen.push(x)
      "Late(" + show(x.a, seen) + ", " + show(x.b, seen) + ", " + show(x.c, seen) + ")"
    when Pt, Geo::Box, Geo::Span, Pair, Kw, Val
      seen.push(x)
      x.class.name + "(" + show(x.a, seen) + ", " + show(x.b, seen) + ")"
    when Unit then "Unit"
    else x.inspect
    end
  end
  def try(s)
    x = Marshal.load(s)
    puts show(x)
    p Marshal.dump(x)
  rescue ArgumentError, TypeError => e
    p e.class, e.message
  end
RUBY

class MarshalProgram
  LEAVES = ["nil", "true", "false", "0", "5", "-7", "300", "-70000", "2**30", "2**40", "-2**62", "2**70", "1.5", "-0.0", "0.1", "1e300", ":a", ":\"b c\"", ":あ",
            "1..3", "(1...)", "Rational(1, 3)", "Unit.new"].freeze

  def initialize(rng) = @rng = rng

  def pick(list) = list[@rng.rand(list.size)]

  # 値を1つずつ変数に入れ、後の値から前の変数を指す
  def graph
    @names = []
    out = Array.new(@rng.rand(3..7)) do |i|
      line = "v#{i} = #{made}"
      @names << "v#{i}"
      line
    end
    changeable = out.grep(/= (?:\[|Pt|Late|Pair)/).map { _1[/\Av\d+/] }
    @rng.rand(3).times do
      next if changeable.empty?

      v = pick(changeable)
      line = out.find { _1.start_with?("#{v} =") }
      out << (line.include?("= [") ? "#{v}.push(#{value})" : line.include?("Late") ? pick(["#{v}.b = #{value}", "#{v}.c = #{value}", "#{v}.flip", "#{v}.add(#{value})"]) : "#{v}.a = #{value}")
    end
    out
  end

  def value = @names.any? && @rng.rand < 0.5 ? pick(@names) : pick(LEAVES)

  def made
    case @rng.rand(12)
    when 0, 1 then "[#{Array.new(@rng.rand(4)) { value }.join(", ")}]"
    when 2 then "{ k: #{value}, #{@rng.rand(9)} => #{value} }"
    when 3 then "Pt.new(#{value}, #{value})"
    when 4 then "Pt3.new(#{value}, #{value}, #{value})"
    when 5, 6 then "Late.new"
    when 7 then "Geo::#{pick(["Box.new(#{value})", "Span.new(#{value}, #{value})"])}"
    when 8 then "Pair.new(#{value}, #{value})"
    when 9 then pick(["Kw.new(a: #{value}, b: #{value})", "Val.new(#{value}, #{value})"])
    when 10 then "+#{pick(["s", "é", "", "a\\0b"]).then { "\"#{_1}\"" }}"
    else "\"\\xFF#{@rng.rand(9)}\".b"
    end
  end

  # CRuby が書いたバイトと、それを壊したもの
  def bytes(lines)
    TOPLEVEL_BINDING.eval(CLASSES) unless defined?(Pt)
    s = Object.new.instance_eval("#{lines.join("\n")}\nMarshal.dump([#{@names.last(3).join(", ")}])")
    s = case @rng.rand(5)
        when 0 then s.byteslice(0, @rng.rand(2..s.bytesize))
        when 1 then s.dup.tap { |t| t.setbyte(@rng.rand(2...t.bytesize), @rng.rand(256)) }
        when 2 then s.gsub(/Pt|Val/n) { |m| m.sub(/\A./n, "Q") }
        else s
        end
    "\"#{s.bytes.map { |b| format("\\x%02X", b) }.join}\".b"
  end

  def source
    lines = graph
    tail = @names.map { |v| pick(["p Marshal.dump(#{v})", "puts show(Marshal.load(Marshal.dump(#{v})))"]) }
    if @rng.rand < 0.6
      other = bytes(lines)
      tail << "try(#{other})"
    end
    all = "[#{@names.join(", ")}]"
    tail << "w = Marshal.load(Marshal.dump(#{all}))" << "puts show(w)" << "p Marshal.dump(w) == Marshal.dump(#{all})"
    tail << "w.each { |x| p x.instance_variables if x.is_a?(Pt) || x.is_a?(Late) }" if @rng.rand < 0.5
    "#{CLASSES}#{SHOW}#{lines.join("\n")}\n#{tail.join("\n")}\n"
  end
end

rng = Random.new(opts[:seed])
RandomCompare.compare("marshal-object-check", opts[:seed], Array.new(opts[:count]) { MarshalProgram.new(rng).source })
