# frozen_string_literal: true

# 値として使うモジュール（docs/decisions/2026-12-25-module-values.md）のランダムな差分テスト。
#
#   $CRUBY harness/module_value_check.rb [--seed N] [--count N]
#
# モジュールを、変数・配列・Hash・引数・戻り値・定数に流し、呼び出し・比較・表示・例外の文面を見せる。

require_relative "random_compare"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/module_value_check.rb [--seed N] [--count N]"
  end
end

class ModuleValueProgram
  BUILT_IN = %w[Comparable Enumerable Kernel].freeze

  def initialize(rng) = @rng = rng

  def source
    @mods = %w[Json Yaml Mo].first(1 + @rng.rand(3))
    @late = @rng.rand(8).zero? ? @mods.last : nil
    parts = @mods.map { |m| [m, module_text(m)] }
    head = parts.reject { _1[0] == @late }.map(&:last)
    [*head, class_text, *Array.new(2 + @rng.rand(3)) { send(pick(%i[variable listed keyed passed picked matched asked failed built_in constant shown raised patterns])) }, *parts.find { _1[0] == @late }&.last, *(listed if @late)].join("\n")
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def int = @rng.rand(4)
  def mod = pick(@mods)
  # モジュールの値か、紛らわしい値
  def value = pick([mod, mod, mod, "Plain", "Sub", "Plain.new", "Integer", "nil", "3", "\"#{mod}\"", *(BUILT_IN if @rng.rand(3).zero?)])
  def rescued(body, show = "\"\#{e.class}: \#{e.message}\"") = "begin\n  #{body}\nrescue NoMethodError, ArgumentError, TypeError, NameError => e\n  puts #{show}\nend"

  def module_text(m)
    extra = [
      "  LIMIT = #{int}\n  def self.limit = LIMIT", "  @n = #{int}\n  def self.tick = @n += 1", "  class << self\n    def twice(x) = [x, x]\n  end", "  def helper = 1",
      "  class Inner\n    def v = #{int}\n  end\n  def self.build = Inner.new.v", "  def self.each\n    yield 1\n    yield 2\n  end", "  def self.me = self", *(["  def self.to_s = \"<#{m}>\"", "  def self.===(o) = o == #{int}", "  def self.name = \"other\""] if @rng.rand(6).zero?), "  def self.call(x) = x", "  class << self\n    attr_accessor :level\n  end", "  def self.zero? = true",
      *("  puts self" if @rng.rand(3).zero?), *("  puts name" if @rng.rand(3).zero?), *("  p self.class" if @rng.rand(3).zero?),
    ].sample(@rng.rand(3), random: @rng)
    "module #{m}\n  def self.load(s) = \"#{m[0]}\#{s}\"\n  def self.pair(a, b = #{int}) = [a, b]\n#{extra.join("\n")}\nend"
  end

  def class_text = "class Plain\n  def self.load(s) = [s]\n  def to_s = \"plain\"\nend\nclass Sub < Plain; end"

  # 値 x に対して見せる文
  def shows(x)
    pick(["p #{x}", "puts #{x}", "puts \"v \#{#{x}}\"", "p #{x} == #{value}", "p #{x} != #{mod}", "p #{x}.inspect", "p #{x}.class", "puts #{x}.class.name", "p [#{x}]", "p({ k: #{x} })", "p #{x}.nil?", "p #{x}.frozen?", "p #{x}.hash == #{mod}.hash",
          "p #{x}.equal?(#{mod})", "p #{x}.eql?(#{mod})", "p !#{x}", "puts \"%s\" % #{x}", "p #{x} === #{value}", "p #{value} === #{x}", "p #{x}.itself", "p [#{x}, #{value}].uniq.size", "p [#{x}] - [#{mod}]", "p #{x}.class == Module",
          rescued("p #{x}.load(#{int})"), rescued("p #{x}.pair(#{Array.new(@rng.rand(4)) { int }.join(", ")})"), rescued("p #{x}.missing"), rescued("p #{x}.name"), rescued("p #{x}.#{pick(%w[limit tick build me zero? level])}"),
          rescued("p #{x}.twice(#{int})"), rescued("#{x}.each { |i| p i }"), rescued("p #{x}.(#{int})"), rescued("p #{x} + 1"), rescued("p #{x} <=> #{mod}"), rescued("p [#{x}, 1].sort"), rescued("p 1 + #{x}"), rescued("p #{x}.is_a?(Module)"),
          rescued("p #{x}.send(:load, 1)"), rescued("p #{x}.public_send(:pair, 1)"), rescued("p #{x}.respond_to?(:load)"), rescued("p #{x}.method(:load).call(2)"), rescued("p #{x}.new"), rescued("p #{x}.to_s"), rescued("p #{x}&.load(1)")])
  end

  def variable = "v = #{value}\n#{shows("v")}\n#{"v = #{value}\n" if @rng.rand(3).zero?}#{shows("v")}"
  def listed = "[#{Array.new(1 + @rng.rand(3)) { value }.join(", ")}].each do |m|\n#{shows("m")}\nend"
  def keyed = "h = { #{mod} => 1, a: #{mod} }\n#{pick(["p h[#{value}]", "p h", "p h[:a]", "p h.key(1)", "p h.size", "#{shows("h[:a]")}", "h[#{value}] = 2\np h.size"])}"
  def passed = "def use(m, x) = m.load(x)\n#{rescued("p use(#{value}, #{int})")}\ndef give(m) = m\ng = give(#{value})\n#{shows("g")}"
  def picked = "w = [#{value}, #{value}][#{@rng.rand(2)}]\n#{shows("w")}\nif w then p 1 else p 2 end"
  def matched = "c = #{value}\n#{pick(["case c\nwhen #{mod} then p 1\nelse p 2\nend", "case #{value}\nwhen c then p 1\nelse p 2\nend", "p [1, nil, Plain.new].grep(c).size", "p [1, 2].any?(c)", "case c\nin #{mod} then p 1\nelse p 2\nend"])}"
  def asked = "t = #{value}\n#{pick(["puts t.class", "p t.class", "p [t].map(&:class)", "p t.class.class", "p t.class == Class", "p t.is_a?(Plain)", "p defined?(t.load)", "p t.instance_of?(Class)"])}"
  def failed = "f = #{value}\n#{rescued("f.#{pick(["missing(1)", "load", "load(1, 2)", "pair", "upcase", "size"])}", pick(["e.message", "e.message.size", "e.message.lines.first", "e.class", "e.inspect", "e", "e.message.upcase", "e.full_message"]))}"
  def built_in = "b = #{pick(BUILT_IN)}\n#{pick(["p b", "p b.name", "p b === 1", "p b === []", "p b === Plain.new", "p [1, \"a\", [1], nil, { a: 1 }].grep(b)", "case 1.5\nwhen b then p 1\nelse p 2\nend", "p b.class", "p b == #{value}", "p [b, 1].size", rescued("p b.missing")])}"
  def raised = "[#{Array.new(3) { pick([mod, "ArgumentError", "Plain", "KeyError", "Integer"]) }.join(", ")}].each do |k|\n#{rescued("raise k, \"m#{int}\"")}\nend"
  def patterns = "k = #{value}\n#{rescued(pick(["p k.class === k", "p [k, 1].grep(k.class).size", "p k.class.new", "p #{mod} < #{mod}", "p k < Object", "p k.ancestors.size", "p #{mod}.include?(Kernel)", "raise k", "p [1].fetch(k)", "p \"a\" + k", "p k.freeze == k"]))}"
  def constant = "Alias#{@rng.rand(100)} = #{mod}\nAl = [#{value}].first\n#{shows("Al")}"
  def shown = "puts [#{value}, [#{mod}]], #{mod}\np [#{mod}, #{value}].map { |x| x.to_s }"
end

rng = Random.new(seed)
RandomCompare.compare("module-value-check", seed, Array.new(count) { ModuleValueProgram.new(rng).source })
