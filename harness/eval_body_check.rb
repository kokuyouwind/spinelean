# frozen_string_literal: true

# 呼び出し元がわからない Proc と、`class_eval`・フックの本体の書き換えの、ランダムな差分テスト（docs/decisions/2026-12-25-packed-procs.md）。
#
#   $CRUBY harness/eval_body_check.rb [--kind KIND] [--seed N] [--count N]
#
# procs: 必須でない引数を持ち、どこから呼ばれるかが文面から決まらない Proc と、キーワード引数で呼ぶ Method の値
#        （source_rewrite_packed_procs.rb・source_rewrite_method_keywords.rb）、
# bodies: `class_eval` の文字列とブロック（source_rewrite_eval_bodies.rb）、
# hooks: included・extended・inherited などの本体（source_rewrite_hook_bodies.rb）と、`extend Enumerable` したクラス
#        （source_rewrite_class_enumerable.rb）。
# 書き換えの前と後を CRuby で動かし、意味論でも動かして、出力と終了のしかたが同じかを比べる。

require "etc"
require "optparse"
require_relative "runners"
require_relative "source_rewrite"
require_relative "rewrite_output"

opts = { kind: "procs", seed: 1, count: 300 }
OptionParser.new do |o|
  o.on("--kind KIND", %w[procs bodies hooks]) { opts[:kind] = _1 }
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class RandomBodies
  def initialize(rng) = @rng = rng

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p
  def some(range, &) = Array.new(@rng.rand(range), &)
  def guard(body) = "begin\n#{body}\nrescue StandardError => e\np e.class\nend"
end

class PackedProcProgram < RandomBodies
  VALUES = ["1", ":s", "nil", "[7, 8]", "[9]", "[]", "(puts 6; 2)", "\"t\"", "[[5, 6], 4]"].freeze
  LISTS = [["a", "a"], ["a, b", "[a, b]"], ["a, b = 5", "[a, b]"], ["*r", "r"], ["a, *r", "[a, r]"], ["*r, z", "[r, z]"], ["a = 1, *r", "[a, r]"], ["", "0"], ["a, &b", "b ? [a, b.call(3)] : [a]"], ["a, (b, c)", "[a, b, c]"],
           ["k: 1", "k"], ["a, k: 2", "[a, k]"], ["a, k:", "[a, k]"], ["a, **o", "[a, o]"], ["a, b = a, k: b", "[a, b, k]"]].freeze

  def source
    out = ["class U\ndef call(*x) = [:u, x]\ndef each = yield(1)\nend", "def id(x) = x", "def meth(a, k: 1) = [a, k]", "def run(f, *xs) = f.call(*xs)", "def give(f) = [1, [2, 3]].map(&f)"]
    list = some(2..4) { literal }
    list << "U.new" if chance(0.4)
    list << "method(:meth)" if chance(0.3)
    out << "fs = [#{list.join(", ")}]"
    some(3..7) { out << guard(statement(list.size)) }
    "#{out.join("\n")}\n"
  end

  private

  def literal
    list, shown = pick(LISTS)
    body = pick([shown, shown, "(next #{shown}); 0", "puts \"in\"; #{shown}"])
    chance(0.5) ? "proc { |#{list}| #{body} }" : "lambda { |#{list}| #{body} }"
  end

  def args = [*some(0..3) { pick(VALUES) }, *(["k: 4", "**{ k: 5 }", "j: 6"].sample(random: @rng) if chance(0.25))].join(", ")

  def statement(size)
    f = "fs[#{@rng.rand(size)}]"
    case @rng.rand(10)
    when 0, 1 then "p #{f}.call(#{args})"
    when 2 then "p #{f}.(#{args})"
    when 3 then "fs.each { |f| p f.call(#{args}) }"
    when 4 then "p run(#{f}, #{some(0..2) { pick(VALUES) }.join(", ")})".sub(", )", ")")
    when 5 then "g = id(#{f})\np g.call(#{args})"
    when 6 then "p give(#{f})"
    when 7 then "p #{f}.call(#{pick(VALUES)}) { |y| [y] }"
    when 8 then "p #{f}.is_a?(Proc), #{f}.nil?"
    else "x = #{pick(VALUES)}\np #{f}.call(*[x, 2].first(#{@rng.rand(3)}))"
    end
  end
end

class BodyProgram < RandomBodies
  NAMES = %w[f g h].freeze

  def source
    @made = chance(0.3) ? [] : [:private]
    out = ["LIMIT = 3\nclass K\nattr_accessor :v\ndef initialize(v) = @v = v\nend", "module M\ndef mm = 0\nend", "$log = []"]
    out << "class A < K\n#{some(2..5) { inside }.join("\n")}\nend"
    some(1..3) { out << outside }
    out << "class K; include M; end" if chance(0.5)
    out << "class B < K\n#{some(1..3) { inside }.join("\n")}\nend"
    out << "o = A.new(4)"
    text = out.reject { _1.start_with?("class B") }.join("\n")
    (NAMES + %w[t u w]).each { |m| out << guard("p o.#{m}") if text.match?(/def #{m}\b|:#{m}\b|make "?#{m}/) }
    out << guard("p A.s") if text.include?("self.s")
    out << guard("p A.got") if text.include?("self.got")
    out << "p $log"
    "#{out.join("\n")}\n"
  end

  private

  def name = pick(NAMES)
  def body = pick(["1", "v", "v + LIMIT", "[:b, v]", "self.class.name", "@v = v * 2"])
  def definition = "def #{name} = #{body}"
  def text(source) = chance(0.5) ? "\"#{source.gsub(/["\\]/) { "\\#{_1}" }.gsub("\n", "\\n")}\"" : "<<~T#{pick(["", ", \"f.rb\", 7"])}\n#{source}\nT"

  # 本体ごとに1度だけ
  def once(key, text) = @made.include?(key) ? definition : (@made << key; text)

  # クラスの本体の文
  def inside
    word = pick(%w[class_eval module_eval class_exec])
    case @rng.rand(13)
    when 0 then "#{word} do\n#{definition}\n#{definition}\nend"
    when 1 then once(:x, "x = #{@rng.rand(5)}\n#{word} { y = x; x += 1; $log << y }\n$log << x")
    when 2 then "class_eval #{text("#{definition}\ndef t = __LINE__")}"
    when 3 then once(:got, "class_eval #{text("z = 2; @got = z * LIMIT")}\ndef self.got = @got")
    when 4 then "%w[#{NAMES.shuffle(random: @rng).first(2).join(" ")}].each { |n| class_eval \"def \#{n} = [:\#{n}, v]\" }"
    when 5 then once(:private, "#{word} do\nprivate\n#{definition}\nend\n#{definition}")
    when 6 then once(:private, "private\n#{definition}\n#{word} { #{definition} }\npublic")
    when 7 then "class_exec(1, #{pick(["2", "[2]", "LIMIT"])}) { |a, b| $log << [a, b]; attr_reader :r }"
    when 8 then once(:s, "def self.s = #{word} { @got }")
    when 9 then once(:make, "def self.make(n, k) = class_eval(\"def \#{n}\\nv + \#{k}\\nend\")\nmake :u, 1\nmake \"w\", 2")
    when 10 then "#{word.sub("exec", "eval")} do |k|\n$log << k.name\nend"
    when 11 then "#{word} do\nclass_eval \"#{definition}\"\n$log << name\nend"
    else definition
    end
  end

  # 外からの文
  def outside
    k = pick(%w[A K])
    k = once(:M, "M").then { |x| x == "M" ? x : k } if chance(0.2)
    case @rng.rand(k == "M" ? 3 : 8)
    when 0 then "#{k}.class_eval do\n#{definition}\nend"
    when 1 then "$log << (#{k}.class_eval { #{definition} })"
    when 2 then "x = #{k}.class_eval do\n#{definition}\n#{pick(["name", "1 + 1", ":done"])}\nend\n$log << x"
    when 3 then "n = 1\n#{k}.module_eval do\nn += 1\n$log << n\ndefine_method(:w) { n }\nend\nn = 7"
    when 4 then "#{k}.class_eval #{text(definition)}"
    when 5 then "def late#{n = @rng.rand(100)} = #{k}.class_eval { def #{name} = :late }\n#{chance(0.6) ? "late#{n}" : ""}"
    when 6 then "$log << #{k}.class_exec(2, 3) { |a, b| [a, b] }"
    else "#{k}.class_eval { |c| $log << c.name }"
    end
  end
end

class HookProgram < RandomBodies
  def source
    hook = pick(%w[included extended prepended inherited append_features])
    out = ["def show(v) = (puts \"show \#{v.inspect}\"; v)", "class Top\nend"]
    out << (hook == "inherited" ? "class H\nLIMIT = 2\n#{parts}\n#{definition(hook)}\nend" : "module H\nLIMIT = 2\n#{parts}\n#{definition(hook)}\ndef own = :own\nend")
    mix = { "extended" => "extend", "prepended" => "prepend" }.fetch(hook, "include")
    out << "LIMIT = 9" if chance(0.4)
    %w[A B].each do |k|
      up = hook == "inherited" ? pick(%w[H H Top]) : "Top"
      out << "class #{k} < #{up}\n#{"@seen = [1]\n" if chance(0.3)}#{"#{mix} H\n" if hook != "inherited" && chance(0.8)}def self.seen = @seen\ndef self.all = @all\ndef n = 5\n#{compared}\n#{enumerable}\nend"
    end
    out << "A.#{mix}(H)" if hook != "inherited" && !out[-2].include?("#{mix} H") && chance(0.7)
    has = ->(k) { out.any? { |t| t.start_with?("class #{k}") && t.match?(/(?:include|extend|prepend) H$|< H$/) } || (k == "A" && out.last == "A.#{mix}(H)") }
    asks = { "seen" => "", "all" => "", "new.n" => "", "fns" => "(Fns)", "new.f" => "def f =", "new.g" => ":g)", "new.label" => ":label)", "sort" => "extend(Enumerable)", "max" => "extend(Enumerable)", "map { |x| x + 1 }" => "extend(Enumerable)", "new.own" => "def own" }
    text = out[2]
    pairs = %w[A B].to_h { |k| [k, out.find { |t| t.start_with?("class #{k}") }.include?("def self.each")] }
    %w[A B].each do |k|
      with = has.(k)
      asks.each do |m, need|
        next if need != "" && !(with && text.include?(need)) || need == "extend(Enumerable)" && !pairs[k] || m == "new.own" && mix == "extend"

        out << guard("p #{k}.#{m}") if chance(0.8)
      end
    end
    "#{out.join("\n")}\n"
  end

  private

  def parts = "module Fns\ndef fns = [:fns, LIMIT]\nend\ndef self.note(k) = puts(\"note \#{k}\")"
  def compared = "def <=>(o) = n <=> o.n"
  def enumerable = chance(0.6) ? "def self.each\nyield 3\nyield 1\nyield 2\nend" : ""

  def definition(hook)
    list = some(1..5) { piece }
    list << "label = \"for \#{base.name}\"\nbase.define_method(:label) { label }" if chance(0.4)
    list.insert(@rng.rand(list.size + 1), "super") if hook == "append_features" || chance(0.2)
    "def self.#{hook}(base)\n#{list.join("\n")}\nend"
  end

  def piece
    case @rng.rand(13)
    when 0 then "base.extend(Fns)"
    when 1 then "base.extend(Enumerable)"
    when 2 then "base.class_eval do\ndef f = [:f, LIMIT, n]\n@seen = LIMIT\nend"
    when 3 then "base.define_method(:g) { [base.name, n, LIMIT] }"
    when 4 then "base.instance_variable_set(:@seen, show(3))"
    when 5 then "base.send(:define_method, :g) { :sent }"
    when 6 then "note(base)"
    when 7 then "base.class_eval \"def f = [n, 1]\""
    when 8 then "puts \"hook \#{base.name}\""
    when 9 then "base.include(Comparable)"
    when 10 then "x = LIMIT\nbase.class_eval { @all = x }"
    when 11 then "[1, 2].each { |i| base.instance_variable_set(:@all, i) }"
    else "base.extend const_get(:Fns) if const_defined?(:Fns)"
    end
  end
end

make = { "procs" => PackedProcProgram, "bodies" => BodyProgram, "hooks" => HookProgram }.fetch(opts[:kind])
rng = Random.new(opts[:seed])
compare_rewrites("eval-body-check（#{opts[:kind]}）", Array.new(opts[:count]) { make.new(rng).source }, "種 #{opts[:seed]}")
