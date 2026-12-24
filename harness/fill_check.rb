# frozen_string_literal: true

# `Rational("1/3")`・`Complex(nil)` のような変換と、Struct・Data の `deconstruct_keys` を補う書き換え（harness/source_rewrite_fill.rb）で、
# 値・評価の順・例外が変わらないかのランダムな差分テスト（docs/decisions/2026-12-24-heap-objects.md）。
#
#   $CRUBY harness/fill_check.rb [--seed N] [--count N]
#
# いろいろな値を渡す変換と、いろいろな名前の並びを渡す `deconstruct_keys`・パターンを並べたプログラムを作り、書き換えの前と後を CRuby で
# 動かして出力を比べる。書き換えたものが対象外で止まったら、そこまでの出力を比べる。

require "optparse"
require_relative "ast"
require_relative "rewrite_output"

opts = { seed: 11, count: 600 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class FillProgram
  HEAD = <<~'RUBY'
    S = Struct.new(:x, :y, :z)
    T = Struct.new(:x) do
      def twice = x * 2
    end
    class U < Struct.new(:x, :y)
      def sum = x + y
    end
    K = Struct.new(:x, :y, keyword_init: true)
    D = Data.define(:x, :y)
    class E < Data.define(:x)
      def show = "e#{x}"
    end
    def note(v) = (puts "note #{v.inspect}"; v)
  RUBY
  RECORDS = ["S.new(1, 2, 3)", "S.new(1)", "T.new(4)", "K.new(x: 1, y: 2)", "U.new(5, \"u\")", "D.new(6, nil)", "E.new([7])", "note(D.new(1, 2))"].freeze
  KEYS = [":x", ":y", ":z", ":w", "\"x\"", "\"q\"", "0", "-1", "-4", "2", "nil", "note(:y)"].freeze
  PATTERNS = ["{ x: Integer => a }", "{ x:, y: }", "{ y: nil }", "{ x: 1, **rest }", "{ x:, **nil }", "[a]", "[a, *]", "[_, b, *c]", "S[x:]", "D(x:, y:)", "E[a]", "U(a, b)", "{ w: }", "{ x: [Integer] }", "[*, 2, *]"].freeze
  DIGITS = ["1", "12", "1_000", "0", "007", "3.25", ".5", "1e3", "2.5e-2", "1__0", "x", "", "1 2", "9" * 20].freeze
  COMPLEX = ["\"1+2i\"", "\"3\"", "\"-1.5\"", "\"abc\"", "\"\"", "\"2-0.5i\"", "\"1x\""].freeze
  SCALARS = ["nil", ":s", "[1]", "{}", "true", "false", "0.5", "-2.75", "0.1", "3", "Rational(3, 4)", "note(1.5)", "2**70"].freeze

  def initialize(rng) = @rng = rng

  def source
    lines = Array.new(4 + @rng.rand(3)) { "begin; #{call}; rescue ArgumentError, TypeError, NoMethodError, ZeroDivisionError, NoMatchingPatternError => err; puts err.class, err.message; end" }
    [HEAD.chomp, *lines].join("\n") + "\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]

  def number = "#{pick(["", "", "-", "+"])}#{pick(DIGITS)}"

  def text
    body = @rng.rand < 0.5 ? number : "#{number}/#{number}"
    "#{pick(["", "", "", " ", "\n"])}#{body}#{pick(["", "", "", " ", "i"])}".inspect
  end

  def value = @rng.rand < 0.5 ? text : pick(SCALARS)

  def call
    case @rng.rand(6)
    when 0, 1 then "p Rational(#{value})"
    when 2 then "p Rational(#{value}, #{value})"
    when 3 then "p Complex(#{@rng.rand < 0.6 ? pick(COMPLEX + SCALARS) : "#{pick(SCALARS)}, #{pick(SCALARS)}"})"
    when 4 then "p #{pick(RECORDS)}.deconstruct_keys(#{pick(["nil", "3", *Array.new(6) { "[#{Array.new(@rng.rand(4)) { pick(KEYS) }.join(", ")}]" }])})"
    else "p((case #{pick(RECORDS)}; #{Array.new(1 + @rng.rand(3)) { |k| "in #{pick(PATTERNS)} then note(#{k});" }.join(" ")}#{" else :no;" if @rng.rand < 0.6} end))"
    end
  end
end

rng = Random.new(opts[:seed])
changed = 0
cut = 0
opts[:count].times do |i|
  source = FillProgram.new(rng).source
  rewritten = SourceRewrite.fill(source)
  next if rewritten == source

  before, status = output(source)
  next unless status == 0

  changed += 1
  after, status = output(rewritten)
  cut += 1 if status == 3
  next if status == 3 ? before.start_with?(after) : status == 0 && before == after

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
  abort "fill-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
abort "fill-check: 比べられたものがありません" if changed.zero?
puts "fill-check: #{opts[:count]} 本を作り、書き換えて動かせた #{changed} 本（途中で対象外になった #{cut} 本を含む）は全部同じ"
