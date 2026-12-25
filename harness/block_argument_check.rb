# frozen_string_literal: true

# `&` で渡す値の読み方（source_rewrite_block_arguments.rb・ast_block_pass.rb・source_rewrite_send.rb の to_proc）の、ランダムな差分テスト
# （docs/decisions/2026-12-25-block-arguments.md）。
#
#   $CRUBY harness/block_argument_check.rb [--seed N] [--count N]
#
# `&b` を受け取って組み込みのメソッド・自作のメソッド・send・super に渡すメソッドを作り、書いたブロック・proc・lambda・Symbol・
# Symbol を入れた変数・`:sym.to_proc`・Hash・Method・nil・Proc にできない値を渡す。書き換えの前と後を CRuby で動かし、
# 意味論でも動かして、出力と終了のしかたが同じかを比べる。

require "etc"
require "optparse"
require_relative "runners"
require_relative "source_rewrite"
require_relative "rewrite_output"

opts = { seed: 1, count: 100 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class BlockProgram
  ONE = %w[map each flat_map sort_by group_by partition find find_index count any? all? none? take_while min_by sum filter_map reverse_each uniq].freeze
  PAIR = %w[select reject filter delete_if keep_if].freeze
  TWO = %w[inject max min sort each_with_index].freeze
  OTHER = %w[then tap first size entries to_a].freeze
  RECEIVERS = ["[3, 1, 2]", "[[1, 2], [3, 4]]", "%w[b a]", "(1..4)", "{ a: 1, b: 2 }", "[]", "K.new(5)"].freeze
  NAMES = %w[to_s odd? size first inspect zero? succ empty? last to_i upcase + <=>].freeze

  def initialize(rng) = @rng = rng

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p

  def source
    out = ["class K\nattr_reader :n\ndef initialize(n) = @n = n\ndef each#{chance(0.5) ? "(&b) = b ? b.call(@n) : :none" : " = block_given? ? yield(@n) : :none"}\n" \
           "def pair#{chance(0.5) ? "(&f) = f.call(@n, 2)" : " = yield(@n, 2)"}\n#{pick(["def map = :plain", "def map(&b) = b.nil? ? 0 : [b.call(@n)]", "def then(&b) = :own"])}\ndef inspect = \"K\#{@n}\"\nend",
           "class L < K\ndef each#{chance(0.5) ? "(&g) = super() { |x| g ? [g.call(x)] : 1 }" : " = super() { |x| [x, 1] }"}\n#{"def pair(&h) = super(&h)" if chance(0.5)}\nend",
           "def twice(n) = n.is_a?(Integer) ? n * 2 : n"]
    @kinds = Array.new(3) { @rng.rand(12) }
    Array.new(@rng.rand(2..4)) do |i|
      out << "#{"m = :#{pick(ONE + PAIR)}\n" if (sent = chance(0.2))}def f#{i}(x, #{"m, " if sent}&b) = #{sent ? "x.#{pick(%w[send __send__ public_send])}(m, &b)" : passing}"
      receiver = pick(RECEIVERS)
      out << "begin\nq = #{value}\nr = f#{i}(#{receiver}, #{"m, " if sent}&q)\np r\nrescue StandardError => e\np e.class\nend"
      out << "begin\nr = f#{i}(#{receiver}#{", m" if sent})#{pick([" { |x| #{body} }", " { |x, y| [x, y].inspect.size }", ""])}\np r\nrescue StandardError => e\np e.class\nend"
    end
    "#{out.join("\n")}\n"
  end

  private

  def passing
    case @rng.rand(9)
    when 0..2 then "x.#{pick(ONE)}(&b)"
    when 3 then "x.#{pick(PAIR)}(&b)"
    when 4 then "x.#{pick(TWO)}(&b)"
    when 5 then "x.#{pick(OTHER)}(&b)"
    when 6 then "(x.is_a?(K) ? x : L.new(1)).each(&b)"
    when 7 then "(x.is_a?(K) ? x : L.new(2)).pair(&b)"
    else "b ? b.call(x) : :nothing"
    end
  end

  def body = pick(["x", "x.inspect", "x == 1", "nil", "twice(x)"])

  def value
    case pick(@kinds)
    when 0..3 then ":#{pick(NAMES)}"
    when 4 then ":#{pick(NAMES)}.to_proc"
    when 5 then "proc { |x| #{body} }"
    when 6 then "->(x) { #{body} }"
    when 7 then "proc { |x, y| [x, y] }"
    when 8 then "{ 1 => :one, 3 => nil }"
    when 9 then "method(:twice)"
    when 10 then "nil"
    else pick(["5", "\"s\"", "[1]", "[:odd?, 5][0]"])
    end
  end
end

rng = Random.new(opts[:seed])
compare_rewrites("block-argument-check", Array.new(opts[:count]) { BlockProgram.new(rng).source }, "種 #{opts[:seed]}")
