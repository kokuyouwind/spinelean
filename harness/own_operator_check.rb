# frozen_string_literal: true

# クラスが自分で定義する演算子と代入のメソッドの書き換えの、ランダムな差分テスト（docs/decisions/2026-12-24-own-operators.md）。
#
#   $CRUBY harness/own_operator_check.rb [--kind KIND] [--seed N] [--count N]
#
# writers: クラス自身の代入のメソッド `def self.x=(v)`（source_rewrite_class_writer.rb）、
# operators: `!`・`!=`・`=~`、変数に入れたクラスの `[]`・`<`、`+` のあるファイルの sum・inject、`<`・`>` のあるファイルの並べ替え
#            （source_rewrite_operators.rb）、
# classes: 演算子をクラス自身だけが定義する（`def self.==(o)` など）プログラム（source_rewrite_operators.rb）。
# 書き換えの前と後を CRuby で動かし、意味論でも動かして、出力と終了のしかたが同じかを比べる。

require "etc"
require "optparse"
require_relative "runners"
require_relative "source_rewrite"
require_relative "rewrite_output"

opts = { kind: "writers", seed: 1, count: 300 }
OptionParser.new do |o|
  o.on("--kind KIND", %w[writers operators classes]) { opts[:kind] = _1 }
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class RandomOperators
  def initialize(rng) = @rng = rng

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p
  def guard(body) = "begin\n#{body}\nrescue StandardError => e\np e.class\nend"
end

class WriterProgram < RandomOperators
  VALUES = ["1", ":a", "nil", "\"s\"", "[1, 2]", "(puts 7; 8)", "$n += 1"].freeze
  BODIES = ["@x = v", "@x = [v]; :ignored", "@x = v\nreturn 0 if v.nil?\n:late", "puts \"set \#{v.inspect}\"; @x = v"].freeze

  def source
    @unknown = chance(0.6)
    out = ["$n = 0"]
    out << "class A\n#{writer}\n#{@unknown ? "def self.x = ($h&.flip; @x)" : "def self.x = @x"}\ndef self.put(v) = (self.x = v)\ndef self.twice(v)\nself.x = v\nself.x\nend\ndef into(v) = self.class.x = v\nend"
    out << "class B < A\n#{chance(0.4) ? writer : ""}\nend"
    out << pick(["class C\nattr_accessor :x\nend", "class C\ndef x = @x\ndef x=(v)\n@x = [:c, v]\nend\nend", "C = Struct.new(:x)", "class C\nend"])
    out << "p A.x" if chance(0.3)
    out << "class D\nclass << self\n#{pick(["attr_accessor :x", "def x = @x\ndef x=(v)\n@x = v.to_s\nend"])}\nend\nend"
    out << "def put(o, v) = (o.x = v)\ndef add(o)\no.x ||= 5\no.x\nend\ndef swap(o)\no.x = nil\no.x ||= (o = A; 6)\no.x += (o = B; 1)\no.x\nend
class H
def initialize(k) = @k = k
def flip = @k = B
def go(n)
@k.x = 1
@k.x += n
@k.x ||= n
[A.x, B.x]
end
end" if @unknown
    Array.new(@rng.rand(4..9)) { out << guard(statement) }
    "#{out.join("\n")}\n"
  end

  private

  def writer = pick(["def self.x=(v)\n#{pick(BODIES)}\nend", "class << self\ndef x=(v)\n#{pick(BODIES)}\nend\nend"])

  def statement
    c, v = pick(%w[A A B D]), pick(VALUES)
    case @rng.rand(11)
    when 0 then "#{c}.x = #{v}\np #{c}.x"
    when 1 then "p(#{c}.x = #{v})\np A.x, B.x"
    when 2 then "#{c}.x ||= #{v}\np #{c}.x"
    when 3 then "#{c}.x = 1\np(#{c}.x += 2)"
    when 4 then "p #{pick(%w[A B])}.put(#{v}), #{pick(%w[A B])}.twice(#{v})"
    when 5 then "p #{pick(%w[A B])}.new.into(#{v}), A.x"
    when 6 then "y = #{c}.x = #{v}\np y"
    when 7 then "a, #{c}.x = 1, #{v}\np a, #{c}.x"
    when 8 then @unknown ? "o = #{pick(%w[A B C.new D])}\np put(o, #{v}), o.x" : "p #{c}.x"
    when 9 then @unknown ? "[#{pick(%w[A B])}, C.new, D].each { |o| p put(o, #{v}), o.x }" : "p [#{c}.x = #{v}]"
    else @unknown ? chance(0.3) ? "$h = H.new(#{c})\np $h.go(2)\n$h = nil" : "p #{pick(%w[add swap])}(#{pick(%w[A B C.new D nil])}), A.x, B.x" : "p(#{c}.x &&= #{v})"
    end
  end
end

class OperatorProgram < RandomOperators
  def source
    @ops = %i[! != =~ + < [] ==].select { chance(0.4) }
    @ops = [:+] if @ops.empty?
    out = ["class V\nattr_reader :n\ndef initialize(n) = @n = n\n#{@ops.filter_map { |o| definition(o) }.join("\n")}\nend"]
    out << "class W < V\n#{definition(pick(@ops)) if chance(0.5)}\nend"
    out << "p V.new(1).n" if chance(0.3)
    out << "class K\n#{%i[[] < +].select { chance(0.5) }.map { |o| definition(o, "self.") }.join("\n")}\nend\nclass L < K\nend"
    out << "def show(v) = v.is_a?(V) ? [:v, v.n] : v"
    Array.new(@rng.rand(4..9)) { out << guard(statement) }
    "#{out.join("\n")}\n"
  end

  private

  def definition(op, on = "")
    case op
    when :! then "def ! = #{pick(["@n == 0", ":not", "nil", "!@n"])}"
    when :!= then "def !=(o) = #{pick([":ne", "o.nil?", "@n != 3"])}"
    when :== then "def ==(o) = #{pick(["o.is_a?(V) && @n == o.n", "false", "nil", "1"])}"
    when :=~ then "def =~(o) = #{pick(["o.to_s.size", "nil", "[@n, o.nil?]"])}"
    when :+ then "def #{on}+(o) = #{on.empty? ? pick(["V.new(@n + (o.is_a?(V) ? o.n : o))", "V.new(@n * 2)", "@n"]) : "[:k, o]"}"
    when :< then "def #{on}<(o) = #{on.empty? ? pick([":lt", "@n < (o.is_a?(V) ? o.n : o)"]) : "[:kl, o]"}"
    when :[] then "def #{on}[](#{pick(["i", "i = 2", "i, j = 3"])}) = [:at, i]"
    end
  end

  def value = pick(["V.new(#{@rng.rand(4)})", "W.new(#{@rng.rand(4)})", "nil", "3", "\"s\"", "0.5", "false"])
  def object = pick(["V.new(#{@rng.rand(4)})", "W.new(#{@rng.rand(4)})"])

  def statement
    case @rng.rand(15)
    when 0 then "x = #{value}\np(!x, !!x)\np :then if !x"
    when 1 then "x, y = #{value}, #{value}\np(x != y, y != x, x != x)"
    when 2 then "x = #{value}\np(x =~ #{pick(["\"a\"", "/s/", object])}, x !~ /s/)"
    when 3 then "p show([#{Array.new(@rng.rand(0..3)) { object }.join(", ")}].sum#{pick(["(V.new(1))", "(0.5)", ""])})"
    when 4 then "p show([#{value}, #{object}].sum { |v| v.is_a?(V) ? v : 1 })"
    when 5 then "p [0.1, 0.2, 0.3, 3].sum, [1, 2].sum(0.1), (1..4).sum, [0.1] .sum { |f| f * 3 }"
    when 6 then "p show([#{object}, #{object}, 1].inject(:+)), [1, 2].inject(5, :+)"
    when 7 then "p show([V.new(1), #{object}].reduce(&:+))"
    when 8 then "k = #{pick(%w[K L V.new(1) [5,6,7]])}\np k[1]"
    when 9 then "[K, L, 4].each { |k| p k < 5 }"
    when 10 then "p [3, 1, 2].sort { |a, b| b <=> a }, [3, 1].min, [#{object}, #{object}].min_by(&:n).n"
    when 11 then "p [#{object}, 3].include?(#{value}), [1, #{object}].index(3), [1, 3].count(3), [#{object}, 3].find_index(3)"
    when 12 then "x = #{object}\np [x] == [x], [x].include?(x), [x].index(x), { a: x } == { a: x }"
    when 13 then "p show(#{object} + 1), show(#{object} + #{object})"
    else "x = #{object}\np show(x < 2)\nx += 1\np show(x)"
    end
  end
end

# 演算子を定義したのがクラス自身だけのプログラム
class ClassOperatorProgram < RandomOperators
  BODIES = {
    :== => ["o.equal?(L) || o.is_a?(Integer)", "nil", "1", "puts(\"eq\") || o.nil?"],
    :=~ => ["o.to_s.size", "nil", "[:km, o]"],
    :+ => ["[:k, o]", "7", "o"],
    :[] => ["[:at, o]"]
  }.freeze

  def source
    out = ["class K\n#{operators}\nend\nclass L < K\n#{operators if chance(0.4)}\nend\nclass M\nend"]
    Array.new(@rng.rand(4..8)) { out << guard(statement) }
    "#{out.join("\n")}\n"
  end

  private

  def operators
    list = BODIES.keys.select { chance(0.5) }
    (list.empty? ? [:==] : list).map { |o| "def self.#{o}(o) = (#{pick(BODIES[o])})" }.join("\n")
  end

  def value = pick(%w[K L K L M 3 nil "a"])

  def statement
    k, l = value, value
    case @rng.rand(10)
    when 9 then "p(K != #{l}, L != #{k}, K == #{k}, K !~ \"a\", #{chance(0.3) ? "[K, 1].rindex(#{l})" : "L == #{l}"})"
    when 0 then "k, l = #{k}, #{l}\np(k == l, l == k, k != l)"
    when 1 then "p [#{k}] == [#{l}], { a: #{k} } == { a: #{l} }, [[#{k}]] == [[#{l}]]"
    when 2 then "k = #{k}\np(1 == k, 0.5 == k, nil == k)"
    when 3 then "xs = [#{k}, #{l}, 1]\np xs.include?(#{value}), xs.index(#{value}), xs.find_index(#{value}), xs.count(#{value})"
    when 4 then "k = #{pick(%w[K L])}\np(k =~ \"a\", \"a\" =~ k, k !~ \"a\")"
    when 5 then "xs = #{pick(["nil", "[K]", "[L, 1]", "[1, 2]"])}\np xs&.sum"
    when 6 then "k = #{pick(%w[K L [1,2,3]])}\np k[1]"
    when 7 then "p (1..4).find_index(#{k}), (1..4).count(#{l}), (1..4).include?(3)"
    else "k = #{pick(%w[K L 4])}\np k + 1"
    end
  end
end

make = { "writers" => WriterProgram, "operators" => OperatorProgram, "classes" => ClassOperatorProgram }.fetch(opts[:kind])
rng = Random.new(opts[:seed])
compare_rewrites("own-operator-check（#{opts[:kind]}）", Array.new(opts[:count]) { make.new(rng).source }, "種 #{opts[:seed]}")
