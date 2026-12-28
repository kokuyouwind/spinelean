# frozen_string_literal: true

# `super` の書き換え（harness/source_rewrite_super.rb）で、呼ばれるメソッド・引数・ブロックが変わらないかのランダムな差分テスト
# （docs/decisions/2026-12-24-super-inheritance.md）。
#
#   $CRUBY harness/super_check.rb [--seed N] [--count N]
#
# 継承と include を重ねたクラスに、同じ名前のメソッドをいろいろな引数とブロックの受け取り方で置き、いろいろな書き方の super で
# つないだプログラムを作る。書き換えの前と後を CRuby で動かして、出力が同じかを比べる。

require "optparse"
require_relative "source_rewrite"
require_relative "rewrite_output"

opts = { seed: 5, count: 1500 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class SuperProgram
  NAMES = %w[foo bar go= == initialize].freeze
  # 引数の並びと、そこで使える変数
  PARAMS = [["", []], ["a", %w[a]], ["a, b = 2", %w[a b]], ["*r", %w[r]], ["a, *r", %w[a r]], ["a, *r, z", %w[a r z]], ["a, k: 5", %w[a k]], ["a = 1, **o", %w[a o]], ["a, k: 5, **o", %w[a k o]]].freeze
  ARGS = ["", "1", "1, 2", "*[1, 2]", "[1]", "1, k: 3", "1, k: 3, z: 7", "a", "*r", "a, z", "a, *r"].freeze
  BLOCKS = ["", "", "", " { |x| [:lit, x] }", "&b", "&nil", "&:to_s"].freeze

  def initialize(rng)
    @rng = rng
    @n = 0
  end

  def source
    @names = NAMES.shuffle(random: @rng).first(1 + @rng.rand(2))
    # 同じ名前は、だいたい同じ引数にする
    @params = @names.to_h { |n| [n, n == "go=" || n == "==" ? PARAMS[1] : pick(PARAMS)] }
    mods = Array.new(@rng.rand(3)) { |i| "M#{i}" }
    text = mods.each_with_index.map { |m, i| type("module #{m}", i.positive? && chance(0.3) ? ["include M#{i - 1}"] : []) }
    classes = Array.new(2 + @rng.rand(3)) { |i| "C#{i}" }
    text += classes.each_with_index.map do |c, i|
      up = i.positive? && chance(0.8) ? " < C#{@rng.rand(i)}" : ""
      type("class #{c}#{up}", mods.select { chance(0.4) }.map { |m| "#{chance(0.85) ? "include" : "extend"} #{m}" }, klass: true)
    end
    calls = Array.new(8) { call(pick(classes)) }
    "#{[*text, *calls].join("\n")}\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p

  def type(head, body, klass: false)
    defs = @names.flat_map { |n| [*(method(n, "") if chance(0.7)), *(method(n, "self.") if klass && n.match?(/\A\w+\z/) && n != "initialize" && chance(0.3))] }
    body += defs
    body << "  def inspect = \"obj\"" << "  attr_reader :v" if klass
    [head, *body.shuffle(random: @rng), "end"].join("\n")
  end

  def method(name, on)
    @n += 1
    list, vars = chance(0.85) ? @params[name] : (name.match?(/\W/) ? PARAMS[1] : pick(PARAMS))
    blk = chance(0.3)
    list = [list, *("&b" if blk)].reject(&:empty?).join(", ")
    body = pick(["[#{@n}, #{vars.join(", ")}]", "[#{@n}, #{parent(vars, blk)}]", "[#{@n}, #{parent(vars, blk)}, #{own(vars, blk)}]", "[#{@n}, #{own(vars, blk)}]", "[1, 2].map { |#{pick(%w[i a])}| #{parent(vars, blk)} }",
                 ("#{vars[0]} = 9\n    [#{@n}, #{parent(vars, blk)}]" unless vars.empty?), "return [#{@n}, #{parent(vars, blk)}] if #{pick(%w[true false])}\n    #{own(vars, blk)}"].compact)
    body = "@v = #{body.sub(/\Areturn (.*) if (\w+)\n/) { "#{$2} ? #{$1} : " }}" if name == "initialize" && !body.include?("\n")
    return "  def #{on}#{name}(#{list}) = #{body}" unless body.include?("\n") || name == "go="

    "  def #{on}#{name}(#{list})\n    #{body}\n  end"
  end

  def own(vars, blk) = pick(["block_given?", "(yield(#{@n}) if block_given?)", *("b&.call(#{@n})" if blk), *("b.nil?" if blk), "self.class.name", *vars])

  def parent(vars, blk)
    return "super" if chance(0.4)

    args = pick(ARGS)
    args = vars[0].to_s if args.scan(/\b[abrz]\b/).any? { |v| !vars.include?(v) }
    b = pick(BLOCKS)
    b = "" if b == "&b" && !blk
    b.start_with?("&") ? "super(#{[args, b].reject(&:empty?).join(", ")})" : "super(#{args})#{b}"
  end

  def call(c)
    name = pick(@names)
    args = pick(["", "1", "1, 2", "1, 2, 3", "1, k: 3"])
    b = pick(["", "", " { |x| [:blk, x] }"])
    e = case name
        when "initialize" then "#{c}.new(#{args})#{b}.v"
        when "go=" then "(o = #{c}.allocate; o.go = 4)"
        when "==" then "#{c}.allocate == 4"
        else chance(0.25) ? "#{c}.#{name}(#{args})#{b}" : "#{c}.allocate.#{name}(#{args})#{b}"
        end
    e = "(o = #{c}.new(#{args}); o#{e[/\.(foo|bar).*/m] || ".v"})" if !e.include?(".v") && e.include?("allocate.") && @names.include?("initialize")
    "begin; p(#{e.gsub(".allocate", ".new")}); rescue NoMethodError, TypeError, ArgumentError, LocalJumpError => e; puts e.class, e.message; end"
  end
end

# include と extend の両方をしたモジュールの super と、クラスの関数の super がある形（docs/decisions/2026-12-29-stdin-limit-env-replace.md）
FOUND = [<<~'RUBY'].freeze
  module M0
    def foo(a) = [1, super]
  end
  class C0
    def self.foo(a, &b) = [3, a]
    def foo(a) = [2, a]
  end
  class C1 < C0
    def self.foo(a) = [5, super(a, &nil)]
    include M0
  end
  class C2 < C0
    extend M0
  end
  p C1.new.foo(1), C1.foo(1), C2.foo(1)
RUBY

rng = Random.new(opts[:seed])
changed = 0
opts[:count].times do |i|
  source = FOUND[i] || SuperProgram.new(rng).source
  before, status = output(source)
  next unless status == 0

  rewritten = SourceRewrite::SuperPass.new(source, Prism.parse(source).value, SourceRewrite::Counter.new(0, {})).run
  next if rewritten == source

  changed += 1
  after, status = output(rewritten)
  next if status == 0 && before == after

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
  abort "super-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
abort "super-check: 比べられたものが少なすぎます（#{changed} 本）" if changed < opts[:count] / 10
puts "super-check: #{opts[:count]} 本を作り、書き換えて動かせた #{changed} 本は全部同じ"
