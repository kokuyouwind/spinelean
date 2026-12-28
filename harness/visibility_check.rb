# frozen_string_literal: true

# `private`・`protected`・`public`・`private_class_method` の書き換え（harness/source_rewrite_visibility.rb）で、値・評価の順・例外が
# 変わらないかの、ランダムな差分テスト（docs/decisions/2026-12-24-visibility.md）。書き換えの前後を CRuby で動かして比べる。
#
#   $CRUBY harness/visibility_check.rb [--seed N] [--count N]

require "optparse"
require_relative "source_rewrite"
require_relative "rewrite_output"
Encoding.default_external = Encoding::UTF_8

opts = { seed: 7, count: 1500 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

# モジュールと、継承するクラスに、いろいろな可視性のメソッドを置き、クラスの中・外と、ほかのクラスのメソッドから呼ぶ
class VisibilityProgram
  NAMES = %w[A B C D].freeze
  METHODS = %w[f g h].freeze

  def initialize(rng)
    @rng = rng
    @n = 0
  end

  def source
    @up = {}
    @mix = chance(0.4)
    out = []
    # `module_function` のメソッドは、include したクラスでは private になる
    copied = pick(METHODS)
    out << ["module M", *members("M", 2), *("  def #{copied}(a = 0) = [:copied, a]\n  module_function :#{copied}" if chance(0.1)), "end"].join("\n") if @mix
    NAMES.first(2 + @rng.rand(3)).each_with_index { |c, i| out << klass(c, i.positive? && chance(0.7) ? pick(@up.keys) : nil) }
    out << "def outer(x) = x.#{pick(METHODS)}(1)" if chance(0.3)
    out << klass(pick(@up.keys), nil, again: true) if chance(0.15)
    out << "class Plain; def method_missing(n, *a) = [:missing, n, a]; def respond_to_missing?(n, all = false) = n == :g; end" if chance(0.1)
    # 使った後に開き直して、可視性や定義を変える
    later = chance(0.5)
    5.times do
      out << use
      out << (chance(0.7) ? klass(pick(@up.keys), nil, again: true) : marks(pick(@up.keys))) if later && chance(0.5)
    end
    out.join("\n") + "\n"
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(p) = @rng.rand < p

  def klass(c, up, again: false)
    @up[c] = up unless again
    ["class #{c}#{" < #{up}" if up}", *("  include M" if @mix && !again && chance(0.4)), *("  attr_accessor :v" unless again), *members(c, 3), *(callers unless again), "end"].join("\n")
  end

  # 上のクラスから来るものも含めて、可視性だけを変える
  def marks(c)
    m = pick(METHODS)
    body = pick(["private :#{m}", "public :#{m}", "protected :#{m}", "private_class_method :#{m}", "public_class_method :#{m}", "class << self; private :#{m}; end"])
    "class #{c}; #{body}; end"
  end

  def members(c, count)
    kinds = %w[private protected public]
    METHODS.shuffle(random: @rng).first(1 + @rng.rand(count)).flat_map do |m|
      d = "def #{m}(a = 0) = #{pick(["[:#{c}#{@n += 1}, a]", "(puts \"#{c}##{m}\"; a)", "[self.class, a]"])}"
      k = pick(kinds)
      # 本体の途中で動く文
      # 動くかどうかが条件で決まる def
      next ["  z = #{pick(%w[ARGV.empty? ARGV.any?])} && (#{d})"] if chance(0.03)
      next ["  #{d}", "  puts((new.#{m} rescue $!.message).inspect)", "  #{k} :#{m}"] if chance(0.05)

      case @rng.rand(7)
      when 0 then ["  #{d}"]
      when 1 then ["  #{k} #{d}"]
      when 2 then ["  #{d}", "  #{k} :#{m}"]
      when 3 then ["  #{k}", "  #{d}"]
      when 4 then ["  def self.#{m}(a = 0) = [:#{c}, a]", "  private_class_method :#{m}"]
      when 5 then ["  #{d}", "  alias #{pick(METHODS)} #{m}"]
      else ["  #{k}", "  #{d}", "  #{pick(kinds)}"]
      end
    end
  end

  # クラスの中からの呼び出し
  def callers
    m = pick(METHODS)
    ["  public",
     "  def ask(x) = #{pick(["x.#{m}(2)", "self.#{m}(2)", "#{m}(2)", "[x].map { |y| y.#{m} }", "x.respond_to?(:#{m})", "x.send(:#{m}, 3)", "x.public_send(:#{m}, 3)", "public_send(:#{m})", "x.instance_exec(self) { |y| y.#{m} }", "x.instance_exec(self) { #{m}(6) }", "x.method(:#{m}).call(7)", "(x.v ||= x.#{m}(5))"])}",
     *("  def self.ask(x) = #{pick(["x.#{m}(4)", "#{m}(4)", "self.#{m}"])}" if chance(0.4))]
  end

  def use
    c, d = pick(@up.keys), pick(@up.keys)
    m = pick(METHODS)
    e = pick(["#{c}.new.#{m}", "#{c}.new.#{m}(p(#{@n += 1}))", "#{c}.new.#{m}(&(puts \"block\"; nil))", "#{c}.#{m}", "#{c}.new.ask(#{d}.new)", "#{c}.new.ask(#{d}.new)", "#{c}.new.ask(#{d}.new)", "#{c}.ask(#{d}.new)",
              "#{c}.new.respond_to?(:#{m})", "#{c}.respond_to?(:#{m})", "outer(#{c}.new)", "#{c}.new.public_send(:#{m}, p(#{@n += 1}))", "#{c}.public_send(:#{m}, 8)", "#{c}.new.instance_exec(#{d}.new) { |x| x.#{m} }", "#{c}.new.method(:#{m}).call", "[#{c}.new, #{d}, 3].map { |x| x.#{m} }", "[#{c}.new, (Plain.new if defined?(Plain))].map { |x| x.#{m}(9) }", "[#{c}.new, #{d}, 3].map { |x| x.respond_to?(:#{m}) }"])
    "begin; x = #{e}; puts x.is_a?(#{c}) ? 1 : x.inspect; rescue NoMethodError => e; puts e.message; end"
  end
end

# 上のクラスで見えないメソッドを、開き直した下のクラスが後で定義し直す形（docs/decisions/2026-12-29-stdin-limit-env-replace.md）
FOUND = [<<~'RUBY'].freeze
  class A
    def g = 1
    def self.s = 1
    private :g
    private_class_method :s
  end
  class B < A
  end
  def t = (p yield) rescue p($!.message)
  t { B.new.g }
  t { B.s }
  class B
    def self.s = 2
    def h = 2
    alias g h
  end
  t { B.new.g }
  t { B.s }
  t { A.s }
RUBY

rng = Random.new(opts[:seed])
changed = 0
opts[:count].times do |i|
  source = FOUND[i] || VisibilityProgram.new(rng).source
  before, status = output(source)
  next unless status == 0

  rewritten = SourceRewrite::VisibilityPass.new(source, Prism.parse(source).value, SourceRewrite::Counter.new(0, {})).run
  next if rewritten == source

  changed += 1
  after, status = output(rewritten)
  next if status == 0 && before == after

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
  abort "visibility-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
abort "visibility-check: 比べられたものが少なすぎます（#{changed} 本）" if changed < opts[:count] / 10
puts "visibility-check: #{opts[:count]} 本を作り、書き換えて動かせた #{changed} 本は全部同じ"
