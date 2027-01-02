# frozen_string_literal: true

# メソッドの表を変える書き方と見る書き方の書き換え（harness/source_rewrite_method_table.rb・source_rewrite_missing.rb・source_rewrite_lists.rb）で、
# 呼ばれるメソッド・例外・答えが変わらないかの、ランダムな差分テスト（docs/decisions/2026-12-24-method-table.md）。
#
#   $CRUBY harness/method_table_check.rb [--seed N] [--count N]
#
# 継承と include を重ねたクラスに、`undef`・`remove_method`・`prepend`・`method_missing`・開き直しと、呼び出し・`respond_to?`・メソッドの一覧を
# ランダムに並べたプログラムを作る。書き換えの前と後を CRuby で動かして、出力が同じかを比べる。

require "optparse"
require_relative "source_rewrite"
require_relative "rewrite_output"

opts = { seed: 7, count: 1500 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class MethodTableProgram
  NAMES = %w[foo bar baz get_a].freeze
  KINDS = %i[table table missing lists].freeze
  MISSING = ["[:mm, name, args]", "name == :foo ? [:mm, args] : super", "return super unless name.to_s.start_with?(\"get_\")\n    [name, args.size]",
             "case name\n    when :bar, :baz then args\n    else super\n    end", "@o.nil? ? super : @o"].freeze
  ANSWERS = ["name == :foo || super", "name.to_s.start_with?(\"get_\")", "true", "%i[bar baz].include?(name) || super"].freeze
  ASKS = %w[method_defined? public_method_defined? private_method_defined? protected_method_defined?].freeze

  def initialize(rng)
    @rng = rng
    @n = 0
  end

  def source
    @kind = pick(KINDS)
    @mods = Array.new(1 + @rng.rand(2)) { |i| "M#{i}" }
    @classes = Array.new(1 + @rng.rand(3)) { |i| "C#{i}" }
    text = @mods.map { |m| space("module #{m}", [], mod: true) }
    @classes.each_with_index do |c, i|
      up = i.positive? && chance(0.7) ? " < C#{@rng.rand(i)}" : ""
      text << space("class #{c}#{up}", mixes(0.3))
      text << use(@classes.first(i + 1)) if chance(0.4)
    end
    2.times { text << (chance(0.6) ? space("class #{pick(@classes)}", mixes(0.3), again: true) : use(@classes)) }
    text += Array.new(6) { use(@classes) }
    "#{text.join("\n")}\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p

  def mixes(p) = @mods.select { chance(p) }.map { |m| "#{@kind == :table && chance(0.6) ? "prepend" : "include"} #{m}" }

  def space(head, body, mod: false, again: false)
    body += NAMES.select { chance(again ? 0.25 : 0.5) }.map { method(_1, mod) }
    body << missing if @kind == :missing && !mod && !again && chance(0.6)
    body << "def respond_to_missing?(name, priv = false) = #{pick(ANSWERS)}" if @kind == :missing && !mod && !again && chance(0.5)
    body << "#{pick(%w[undef undef_method remove_method])} :#{pick(NAMES)}" if @kind == :table && !mod && chance(0.4)
    if @kind == :lists
      body << pick(["attr_accessor :#{pick(NAMES)}", "private", "alias qux foo", "private :#{pick(NAMES)}", "def self.make = new", "def foo = 9 unless method_defined?(:foo)",
                    "class << self; def side = 1; end", "protected", "p method_defined?(:#{pick(NAMES)})"])
    end
    "#{head}\n#{body.map { "  #{_1}" }.join("\n")}\nend"
  end

  def missing
    return "def method_missing(name, *args)\n    #{pick(MISSING)}\n  end" if chance(0.7)

    # 呼び出しをブロックごと配列へ渡す形
    "def method_missing(name, *args, &block)\n    [3, 1].#{pick(%w[send __send__ public_send])}(name, *args, &block)\n  end"
  end

  def method(name, mod)
    @n += 1
    list = pick(["", "", "a = 0", "*r"])
    body = pick(["#{@n}", "[#{@n}, self.class.name]", ("[#{@n}, super]" if mod || chance(0.3)), ("[#{@n}, #{pick(NAMES)}]" if chance(0.2))].compact)
    "def #{name}#{"(#{list})" unless list.empty?} = #{body}"
  end

  def use(classes)
    c = pick(classes)
    m = pick(NAMES)
    e = if @kind == :lists && chance(0.8)
          pick(["#{c}.#{pick(ASKS)}(:#{m})", "#{c}.#{pick(ASKS)}(:#{m}, false)", "#{c}.instance_methods(false).sort", "#{c}.instance_methods.include?(:#{m})", "(#{c}.instance_methods - Object.instance_methods).sort",
                "#{c}.new.methods.include?(:#{m})", "#{c}.private_instance_methods(false).sort", "#{c}.singleton_methods.sort", "%i[foo bar qux].map { |x| #{c}.#{pick(ASKS)}(x) }", "#{c}.instance_methods(false).size"])
        else
          forwards = @kind == :missing ? ["#{c}.new.map { |x| x + 1 }", "#{c}.new.sort", "#{c}.new.first(1)", "#{c}.new.sprintf('a')", "#{c}.new.select(&:odd?)"] : []
          pick([*forwards, "#{c}.new.#{m}", "#{c}.new.#{m}", "#{c}.new.#{m}(1)", "#{c}.new.respond_to?(:#{m})", "[#{c}.new, 3].map { |x| x.respond_to?(:#{m}) }", "\"\#{#{c}.new.#{m}}\"", "[*#{c}.new.#{m}]"])
        end
    "begin; p(#{e}); rescue NoMethodError, ArgumentError => e; puts e.class, e.message; end"
  end
end

PASSES = [SourceRewrite::ListPass, SourceRewrite::ClassCallPass, SourceRewrite::MissingPass, SourceRewrite::UndefPass, SourceRewrite::PrependPass].freeze

# 取り消した所で `super` が届くかどうかだけが違う remove_method（docs/decisions/2027-01-02-remove-before-include.md）
FIXED = <<~'RUBY'.split("#---\n").freeze
  module M
    def g = 2
  end
  class P; end
  class C < P
    def g = 5
    puts "x"
    remove_method :g
  end
  begin
    p C.new.g
  rescue NoMethodError => e
    puts e.message
  end
  class C
    include M
  end
  p C.new.g
  #---
  class P
  end
  module M
    def g = 1
  end
  class C < P
    def g = 2
  end
  class C
    remove_method :g
  end
  begin
    C.new.g
  rescue NoMethodError => e
    puts e.message
  end
  class P
    include M
  end
  p C.new.g
  #---
  class P
  end
  module M
    def g = 1
  end
  class C < P
    def g = 2
  end
  class C
    remove_method :g
  end
  begin
    C.new.g
  rescue NoMethodError => e
    puts e.message
  end
  class P
    extend M
  end
  #---
  module M
    def g = 1
  end
  class P
    prepend M
  end
  class C < P
    def g = 2
  end
  class C
    remove_method :g
  end
  p C.new.g
RUBY

rng = Random.new(opts[:seed])
changed = Hash.new(0)
(FIXED.size + opts[:count]).times do |i|
  source = FIXED[i] || MethodTableProgram.new(rng).source
  before, status = output(source)
  next unless status == 0

  counter = SourceRewrite::Counter.new(0, {})
  rewritten = PASSES.reduce(source) do |src, pass|
    out = pass.new(src, Prism.parse(src).value, counter).run
    changed[pass] += 1 if out != src
    out
  end
  next if rewritten == source

  after, status = output(rewritten)
  next if status == 0 && before == after

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
  abort "method-table-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
(PASSES - [SourceRewrite::ClassCallPass]).each { |k| abort "method-table-check: #{k} が書き換えたものが少なすぎます（#{changed[k]} 本）" if changed[k] < opts[:count] / 50 }
puts "method-table-check: #{opts[:count]} 本を作り、書き換えて動かせたものは全部同じ（#{changed.map { |k, v| "#{k.name.split("::").last} #{v}" }.join("・")}）"
