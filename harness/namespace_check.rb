# frozen_string_literal: true

# モジュールの入れ子の書き換え（harness/source_rewrite_namespaces.rb）で、定数の行き先が変わらないかのランダムな差分テスト
# （docs/decisions/2026-12-23-module-rewrite.md）。
#
#   $CRUBY harness/namespace_check.rb [--seed N] [--count N]
#
# 同じ名前の定数・クラス・モジュールを、トップレベル・入れ子・include・継承・開き直しに重ねて置いたプログラムを作り、メソッドの中から
# `K`・`A::K`・`::K` を読む。中から `class ::A` でトップレベルのクラスも開く。書き換えの前と後を CRuby で動かして、読めた値が同じかを比べる。メソッドは定義の途中でも呼ぶ。

require "optparse"
require_relative "rewrite_output"
require_relative "source_rewrite"

opts = { seed: 5, count: 1500 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class NamespaceProgram
  SPACES = %w[A B C].freeze
  VALUES = %w[K V].freeze

  def initialize(rng)
    @rng = rng
    @n = 0
    @kinds = {}
    @seen = {}
    @calls = []
    @modules = []
    @classes = []
  end

  def source
    top = Array.new(2 + @rng.rand(4)) do
      s = @rng.rand < 0.25 ? "#{pick(VALUES)} = #{@n += 1}" : space(1, "", [])
      @rng.rand < 0.3 && @calls.any? ? "#{s}\n#{show(pick(@calls))}" : s
    end
    "#{(top + @calls.map { show(_1) }).join("\n")}\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]

  def show(call) = "begin; x = #{call}; puts(x.is_a?(Integer) ? x : x.to_s); rescue NameError; puts \"NameError\"; end"

  def reference
    case @rng.rand
    when 0...0.55 then pick(SPACES + VALUES)
    when 0.55...0.85 then "#{pick(SPACES)}::#{pick(SPACES + VALUES)}"
    when 0.85...0.93 then "::#{pick(SPACES + VALUES)}"
    else "#{pick(SPACES)}::#{pick(SPACES)}::#{pick(SPACES + VALUES)}"
    end
  end

  def space(depth, indent, outer)
    name = pick(SPACES)
    # `class ::A` は、どこに書いてもトップレベルのクラス
    root = outer.any? && @rng.rand < 0.2 ? "::" : ""
    path = root.empty? ? outer + [name] : [name]
    kind = @kinds[path] ||= pick(%w[class module])
    superclass = " < #{pick(@classes)}" if kind == "class" && !@seen[path] && @classes.any? && @rng.rand < 0.4
    @seen[path] = true
    body = Array.new(1 + @rng.rand(4)) { member(depth, kind, "#{indent}  ", path) }
    (kind == "class" ? @classes : @modules).push(path.join("::"), name)
    ["#{indent}#{kind} #{root}#{name}#{superclass}", *body, "#{indent}end"].join("\n")
  end

  def member(depth, kind, indent, path)
    r = @rng.rand
    return "#{indent}#{pick(VALUES)} = #{@n += 1}" if r < 0.28
    return "#{indent}include #{pick(@modules)}" if r < 0.42 && @modules.any?
    return space(depth + 1, indent, path) if r < 0.72 && depth < 3

    m = "m#{@n += 1}"
    @calls << "#{path.join("::")}.#{"new." if kind == "class"}#{m}"
    "#{indent}def #{"self." if kind == "module"}#{m} = #{reference}"
  end
end

# 入れ子のクラスの値を `p` で表示する。`p` は引数を全部計算してから表示するので、後の引数が前の引数の値を書き換える形も作る
class PrintProgram
  ARGUMENTS = ["a", "h", "x", "[a, x]", "k", "a.push(x)", "a.pop", "(x += 1)", "h.delete(1)", "(h[x] = k)", "a.size", "[a.shift, a]", "x", "\"\#{a}\"", "(a = [k])"].freeze
  # 既定のブロックを持つ Hash は、読むだけで中身が変わる
  DEFAULTS = ["g", "g[x]", "g[2]", "g.size", "[g, x]", "g.dig(x)", "g.values_at(3)", "[4].map(&g)", "g.default(5)"].freeze
  MAKERS = ["Hash.new { |t, i| t[i] = k }", "Hash::new { |t, i| t[i] = k }", "Table.new { |t, i| t[i] = k }", "Hash\n  .new { |t, i| t[i] = k }", "{}.tap { |t| t.default_proc = proc { |u, i| u[i] = k } }"].freeze
  # 名前からは、a や s を書き換えるとわからない呼び出し
  HIDDEN = ["a", "s", "s.to_s", "a * 2", "f[]", "[1].each(&f)", "b.grow(a)", "b.more(a)", "[2].inject(a, :<<)", "(case 1 when f then 1 end)", "s << \"b\"", "x", "k"].freeze
  # クラスの名前の入った文字列
  TEXTS = ["a.to_s", "[k].to_s", "h.to_s", "k.to_s", "k.name", "a.join(\"-\")", "[k, Integer].map(&:to_s)", "[k].map(&:name)", "h.inspect", "x.to_s", "s", ":p", "[k, :p]"].freeze

  def initialize(rng) = @rng = rng

  def source
    prints = Array.new(1 + @rng.rand(3)) do
      list = [ARGUMENTS, DEFAULTS, HIDDEN, TEXTS][@rng.rand(4)]
      "#{["p ", "p ", "$stdout.puts "][@rng.rand(3)]}#{Array.new(2 + @rng.rand(3)) { list[@rng.rand(list.size)] }.join(", ")}"
    end
    <<~RUBY
      module M
        class C
          def z = 1
        end
      end
      class Table < Hash; end
      class Box
        def grow(a) = a.push(3).size
        alias more grow
      end
      k = M::C
      a = [1, k]
      h = { 1 => k }
      x = 1
      s = +"a"
      b = Box.new
      f = proc { |*| a << 7; false }
      g = #{MAKERS[@rng.rand(MAKERS.size)]}
      #{prints.join("\n")}
    RUBY
  end
end

# 入れ子のクラスの名前と定数の行き先が見える書き方を重ねる: 別名、`class D < self`、`class C < C`、まだない定数・ない定数の NameError の文面、
# `defined?`、フック、`ancestors`、`method(:f).owner`、クラスの関数の中の self、本体の途中の rescue、いくつにも分けたモジュール
class ShownProgram
  SPACES = %w[M N].freeze
  CLASSES = %w[C D E].freeze
  VALUES = %w[K L].freeze
  HOOK = <<~RUBY
    class Base
      def self.inherited(k)
        super
        puts "in \#{k} \#{k.name.size}", k.name.sub("::", "/")
        LOG << k
      end
      def self.me = "\#{self}|\#{name}"
      def self.itself_too = self
      def who = "\#{self.class}"
    end
  RUBY
  PLAIN = <<~RUBY
    class Base
      def self.me = "\#{self}|\#{name}"
      def self.itself_too = self
      def who = "\#{self.class}"
    end
  RUBY
  MIXIN = <<~RUBY
    module Mix
      def self.included(b) = puts("mixed \#{b}")
      def mixed = "\#{self.class.name}"
    end
    module Tag
      def tag(x) = puts("\#{x} \#{self}")
    end
  RUBY

  def initialize(rng)
    @rng = rng
    @n = 0
    @bases = {}
    @paths = []
  end

  def source
    parts = Array.new(2 + @rng.rand(3)) { @rng.rand < 0.8 ? space(pick(SPACES)) : "#{pick(VALUES + CLASSES)} = #{pick(["ArgumentError", (@n += 1).to_s])}" }
    asks = Array.new(4 + @rng.rand(5)) { guarded(ask) }
    asks.insert(@rng.rand(asks.size), space(pick(SPACES))) if @rng.rand < 0.3
    ["LOG = []", pick([HOOK, PLAIN]), MIXIN, *parts, *asks, "puts LOG.map(&:name).join(\",\")"].join("\n") + "\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]

  def guarded(code) = "begin; #{code}; rescue NameError, TypeError, ArgumentError => e; puts e.class, e.message; end"

  def path = @paths.any? && @rng.rand < 0.85 ? pick(@paths) : "#{pick(SPACES)}::#{pick(CLASSES + VALUES)}"

  def ask
    c = path
    pick(["p #{c}", "puts #{c}.me", "p #{c}.itself_too", "puts #{c}.new.who", "p #{c}.ancestors.first(2)", "puts #{c}.ancestors.first", "p #{c}.superclass", "p #{c}.new.f",
          "p #{c}.new.method(:who).owner", "p #{c}.new.g", "p defined?(#{c})", "p defined?(#{c}::K)", "p #{c}::K", "puts #{c}::L", "raise #{c}", "p #{c}.new.is_a?(Base), Base === #{c}.new",
          "x = #{c}; puts x.name, \"\#{x}\".size"])
  end

  def space(name) = ["module #{name}", *Array.new(1 + @rng.rand(4)) { member(name) }, "end"].join("\n")

  def member(space)
    case @rng.rand
    when 0...0.6 then nested(space)
    when 0.6...0.7 then "  #{pick(VALUES)} = #{@n += 1}"
    when 0.7...0.8 then "  #{name = pick(VALUES + CLASSES)} = #{pick(CLASSES + %w[ArgumentError Base])}".tap { @paths << "#{space}::#{name}" }
    when 0.8...0.9 then "  begin\n    p #{pick(VALUES + CLASSES)}\n  rescue NameError => err\n    puts err.message\n  end"
    else "  def self.go = #{pick(VALUES + CLASSES)}"
    end
  end

  def nested(space)
    name = pick(CLASSES)
    path = "#{space}::#{name}"
    known = @bases.key?(path)
    base = @bases[path] ||= pick(["Base", "Base", "Base", "", name, pick(CLASSES), "StandardError"])
    @paths << path
    body = Array.new(@rng.rand(4)) do
      pick(["K = #{@n += 1}", "def f = #{pick(VALUES + CLASSES)}", "def g = [#{pick(VALUES)}, self.class]", "include Mix", "extend Tag\n    tag :t", "class In < self; def f = 5; end",
            "begin; raise \"b\"; rescue => err; puts err.message, self; end", "p #{pick(VALUES)}", "def self.own = \"\#{self}\""])
    end
    ["  class #{name}#{" < #{base}" unless known || base.empty?}", *body.map { "    #{_1}" }, "  end"].join("\n")
  end
end

# 別のプロセスで動かした stdout。定義の途中で止まれば nil
def finished_output(source)
  out, status = output(source)
  out if status == 0
end

rng = Random.new(opts[:seed])
changed = stopped = 0
opts[:count].times do |i|
  source = [NamespaceProgram, ShownProgram, NamespaceProgram, ShownProgram, PrintProgram][i % 5].new(rng).source
  rewritten = SourceRewrite.apply(source)
  next if rewritten == source || (before = finished_output(source)).nil?

  changed += 1
  after, status = output(rewritten)
  # 意味論の対象外で止まる呼び出し（rewrite_output.rb の __sr_out_of_model）に当たったら、そこまでの出力だけを比べる
  next stopped += 1 if status == 3 && before.start_with?(after)
  next if status == 0 && before == after

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後", status == 0 ? after : "（ステータス #{status.inspect} で止まった）\n#{after}"
  abort "namespace-check: #{i} 本目で違う値になりました（--seed #{opts[:seed]}）"
end
abort "namespace-check: 比べられたものがありません" if changed.zero?
puts "namespace-check: #{opts[:count]} 本を作り、書き換えて動かせた #{changed} 本は全部同じ（うち対象外で止まるもの #{stopped} 本）"
