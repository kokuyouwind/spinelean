#!/usr/bin/env ruby
# frozen_string_literal: true

# 定数にブロックを渡す形の書き換えのランダムな差分テスト（CRuby と、書き換えた後の CRuby と、意味論。docs/decisions/2026-12-25-constant-blocks.md）。
# 値にしたクラスの new・変数に入れた親の Class.new・Kernel.proc・既定値のブロックを持つ Hash の to_proc・Object に足したメソッドの中の public_send。
#
#   $CRUBY harness/constant_block_check.rb [--seed N] [--count N]

require "etc"
require "json"
require "optparse"
require_relative "ast"
require_relative "runners"
require_relative "rewrite_output"

class ConstantBlockProgram
  VALUES = ["1", "nil", '"s"', ":a", "[1, 2]", "2.5"].freeze

  def initialize(rng) = @rng = rng

  def source = [*send(pick(%i[built parents kernels defaults sent])), ""].join("\n")

  private

  def pick(list) = list[@rng.rand(list.size)]
  def value = pick(VALUES)
  def flip(a, b = "") = @rng.rand(2).zero? ? a : b
  def guard(line) = "begin; #{line}; rescue ArgumentError, NoMethodError, TypeError, RuntimeError => e; puts e.class, e.message; end"

  # initialize がブロックを取るクラスと、取らないクラスを、値にして new を呼ぶ
  def built
    take = pick(["yield(x)", "yield(x, 2)", "(yield x, x)"])
    extra = pick(["", ", y = 7", ", *y"])
    ks = pick(["[A, B, C]", "[B, A]", "[C, B, D]", "[A, D]"])
    call = pick(["k.new(#{value})", "{ 0 => k }.fetch(0).new(#{value})", "(p 0; k).new((p 1; #{value}))", "k.new", "k.new(#{value}, #{value})", "make(k, #{value})"])
    ["class A; def initialize(x) = @x = x; def show = [:a, @x]; end",
     "class B; def initialize(x#{extra}); @x = x; @y = block_given? ? #{take} : #{pick(['"none"', "y"].first(extra.empty? ? 1 : 2))}; end; def show = [:b, @x, @y]; #{flip("def self.of(v) = new(v)")}; end",
     "class C < B; #{pick(["", "def initialize(x) = super(x) { |v| [v, :c] }", "def initialize(x); super; @z = 1; end", "def show = [:c] + super"])}; end",
     "class D; def show = [:d]; end",
     "def make(k, v) = k.new(v)",
     guard("p B.new(#{value}) { |#{pick(%w[v v,w *v])}| v }.show"),
     guard("p C.new(#{value}) { |v| [v] }.show"),
     "#{ks}.each { |k| #{guard("p #{call}.show")} }",
     guard("p B.respond_to?(:of) ? B.of(3).show : 0"),
     guard("K = #{pick(%w[A B C])}; p K.new(#{value}).show, K.name, K.new(1).is_a?(B)")]
  end

  # 変数や引数に入れた親
  def parents
    up = pick(%w[Base Object String Sub])
    body = pick(["def z = 1", "def z = 1; def self.w = 2", ""])
    head = ["class Base; def b = :b; end", "class Sub < Base; def b = [super]; end"]
    case @rng.rand(4)
    when 0 then head + ["base = #{up}", flip("p base"), "K = Class.new(base) { #{body} }", "p K.superclass, K.name, K.superclass == base", guard("p K.new.z")]
    when 1 then head + ["base = #{up}", flip("base = Sub"), "k = Class.new(base) { #{body} }", "p k.superclass == #{up}, k.new.is_a?(Base)", guard("p k.new.z").sub(", e.message", "")]
    when 2 then head + ["def build(#{flip("n, ")}*a)", flip("  a = [String]"), "  Class.new(a.first) { #{body} }", flip("  a += [1]"), "  a.size", "end", guard("p build(#{up})"), guard("p build(#{up}, #{pick(["1", up])})")]
    else head + ["def build(k)", "  Class.new(k) { #{body} }", "  k", "end", guard("p build(#{up})"), guard("p build(#{pick([up, "Base", "3"])})")]
    end
  end

  def kernels
    on = pick(%w[Kernel ::Kernel])
    args = pick(["|x|", "|x, y|", "|*x|", ""])
    f = pick(%w[proc lambda])
    [flip("def own(&b) = b"), "f = #{on}#{pick(%w[. ::])}#{f} { #{args} #{args.include?("x") ? "x" : "5"} }", guard("p f.call"), guard("p f.call(#{value})"), guard("p f.call(#{value}, 4)"), "p f.lambda?, f.arity",
     "def run = #{on}.#{f} { #{pick(["next 3", "4"])} }.call", "p run"]
  end

  def defaults
    block = pick(["{ |h, k| [k] }", "{ |h, k| h[k] = k.to_s }", '{ |h, k| "d" }'])
    keys = pick(["[:a, 1, :b]", '["a", :a]', "[1, 1, 2]"])
    ["g = Hash.new #{block}", "g[:a] = 1", flip("g = { 1 => 2 }"), "f = g.to_proc", guard("p f.call(:a), f.call(1), f.call(:z)"), "p #{keys}.map(&g), g.size", flip("g[:z] = 9"), guard("p f.call(:z), f.(#{value})"),
     "def each_of(xs, &b) = xs.map(&b)", "p each_of(#{keys}, &g)", "s = :to_s; p #{keys}.map(&s)", "p g", guard("p f.call"), "p f.lambda?"]
  end

  # 動かすまで名前のわからない呼び出し
  def sent
    given = Array.new(4) { pick(["1.try(:succ)", '"ab".try(:center, 6, "*")', "[3, 4].try(:first, 1)", "nil.try(:to_s)", "5.try(:nope)", ":b.try(:size)", "2.try(:extra)", "[1].try(:push, 2, 3)", "Own.new.try(:hi, 4)", "Own.new.try(:extra)", '"ab".try("upcase")', "{ a: 1 }.try(:key?, :a)"]) }
    ["class Object", "  def try(*args#{flip(", &blk")}) = public_send(*args)", "  def extra = :extra", "end", "class Own; def hi(x) = [x]; end", "def ask(o, m) = o.public_send(m)", *given.map { |g| guard("p(#{g})") }, guard("p ask(#{value}, #{pick([":to_s", ":inspect", ":class", ":extra"])})")]
  end
end

if $PROGRAM_NAME == __FILE__
  opts = { seed: 5, count: 200 }
  OptionParser.new do |o|
    o.on("--seed N", Integer) { opts[:seed] = _1 }
    o.on("--count N", Integer) { opts[:count] = _1 }
  end.parse!
  rng = Random.new(opts[:seed])
  sources = Array.new(opts[:count]) { ConstantBlockProgram.new(rng).source }
  bad = sources.find { !Prism.parse(_1).success? }
  abort "constant-block-check: 作ったプログラムに文法の誤りがあります\n#{bad}" if bad
  compare_rewrites("constant-block-check", sources, "seed #{opts[:seed]}")
end
