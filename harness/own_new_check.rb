# frozen_string_literal: true

# クラスが自分で定義する `new`・`allocate` の書き換え（harness/source_rewrite_own_new.rb）で、作られるもの・呼ばれる順・例外が
# 変わらないかの、ランダムな差分テスト（docs/decisions/2026-12-24-own-new.md）。書き換えの前後を CRuby で動かして比べる。
#
#   $CRUBY harness/own_new_check.rb [--seed N] [--count N]

require "optparse"
require_relative "source_rewrite"
require_relative "rewrite_output"
Encoding.default_external = Encoding::UTF_8

opts = { seed: 7, count: 1500 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

# 継承するクラスを並べ、いくつかに new・allocate を定義し、途中で開き直して、いろいろな受け手から作る
class OwnNewProgram
  NAMES = %w[A B C D].freeze
  LISTS = [["", []], ["a", %w[a]], ["a, b = 2", %w[a b]], ["*r", %w[r]], ["a, *r", %w[a r]], ["a, &b", %w[a]], ["a, k: 5", %w[a k]]].freeze

  def initialize(rng)
    @rng = rng
    @n = 0
  end

  def source
    @up = {}
    @make = chance(0.3)
    out = NAMES.first(2 + @rng.rand(3)).each_with_index.flat_map { |c, i| @up[c] = i.positive? && chance(0.6) ? pick(@up.keys) : nil; [klass(c, true), *(use if chance(0.4))] }
    out << "def make(k, *a) = k.new(*a)" if @make
    3.times { out << (chance(0.25) ? klass(pick(@up.keys), false) : use) }
    out.join("\n") + "\n"
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(p) = @rng.rand < p

  def klass(c, first)
    parts = []
    parts << init if first ? chance(0.7) : false
    parts << own("new") if chance(first ? 0.45 : 0.6)
    parts << own("allocate") if chance(0.25)
    parts << "  def self.make(*a) = #{pick(["new(*a)", "self.new(*a)", "allocate", "[new(*a)]"])}" if chance(0.3)
    parts << "  def twin = self.class.#{pick(%w[new(7) allocate])}" if chance(0.2)
    parts << "  def new = :instance" if chance(0.05)
    parts.shuffle!(random: @rng) if chance(0.5)
    ["class #{c}#{" < #{@up[c]}" if first && @up[c]}", *("  attr_accessor :v, :w" if first), *parts, "end"].join("\n")
  end

  def init
    list, vars = pick(LISTS)
    body = pick(["@v = [#{vars.join(", ")}]", "(@v = #{vars[0] || 1}; @w = :w)", "(puts \"init #{@n += 1}\"; @v = #{vars.last || 0})"])
    "  def initialize(#{list}) = #{body}"
  end

  def own(name)
    list, vars = name == "allocate" ? ["", []] : pick(LISTS)
    sup = name == "allocate" ? pick(["super", "super()"]) : pick(["super", "super()", "super(#{vars.reject { _1 == "r" }.join(", ")})", "super(1)", "super(*#{vars.include?("r") ? "r" : "[1]"})"])
    body = pick([sup, "(o = #{sup}; o.w = #{@n += 1}; o)", ":own#{@n += 1}", "[#{sup}]", (vars.include?("a") && name == "new" ? "a == 0 ? :zero : #{sup}" : sup)])
    "  def self.#{name}#{"(#{list})" unless list.empty?} = #{body}"
  end

  def use
    c = pick(@up.keys)
    a = pick(["", "", "1", "0", "1, 2", "3, 4, 5", "1, k: 2"])
    e = pick(["#{c}.new(#{a})", "#{c}.new(#{a})", "#{c}.allocate", "#{c}.make(#{a})", "#{c}.new(#{a}).twin", "[#{@up.keys.join(", ")}].map { |k| k.new(#{a.sub(", k: 2", "")}) }", "(@k = #{c}; @k.new(#{a}))",
              *("make(#{c}, #{a.empty? ? 1 : a})" if @make)])
    "begin; [#{e}].flatten.each { |o| p(o.is_a?(#{c}) ? [o.class, o.v, o.w] : o.is_a?(Symbol) ? o : o.class) }; rescue NoMethodError, ArgumentError => e; puts e.class, e.message; end"
  end
end

rng = Random.new(opts[:seed])
changed = 0
opts[:count].times do |i|
  source = OwnNewProgram.new(rng).source
  before, status = output(source)
  next unless status == 0

  rewritten = SourceRewrite::OwnNewPass.new(source, Prism.parse(source).value, SourceRewrite::Counter.new(0, {})).run
  next if rewritten == source

  changed += 1
  after, status = output(rewritten)
  next if status == 0 && before == after

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
  abort "own-new-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
abort "own-new-check: 比べられたものが少なすぎます（#{changed} 本）" if changed < opts[:count] / 10
puts "own-new-check: #{opts[:count]} 本を作り、書き換えて動かせた #{changed} 本は全部同じ"
