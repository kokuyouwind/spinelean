# frozen_string_literal: true

# 引数の `*xs` と `*r` の書き換え（harness/source_rewrite_splat.rb）で、渡る値・評価の順・例外が変わらないかの
# ランダムな差分テスト（docs/decisions/2026-12-23-splat-arguments.md）。
#
#   $CRUBY harness/splat_check.rb [--seed N] [--count N]
#
# いろいろな形の引数を持つメソッドと、`*xs` を混ぜた呼び出しを並べたプログラムを作り、書き換えの前と後を CRuby で動かして、
# 出力が同じかを比べる。引数の式には、出力するもの・配列を書き換えるものを混ぜる。
#
# 4本に1本は、`==` を定義したクラスと Comparable を include したクラスのオブジェクトを、いろいろなパターンの `case` で調べるプログラム
# （同じ CasePass の書き換え。docs/decisions/2026-12-24-case-when-equality.md）。

require "optparse"
require_relative "ast"
require_relative "rewrite_output"

opts = { seed: 7, count: 800 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class SplatProgram
  HEAD = <<~RUBY
    def note(v) = (puts "note \#{v.inspect}"; v)
    xs = [1, 2, 3]
    ys = ["a", nil]
    es = []
    h = { k: 1 }
  RUBY
  SPLATS = ["*xs", "*xs", "*ys", "*es", "*nil", "*[7, 8]", "*[]", "*h", "*(1..2)", "*5", "*%w[u v]", "*note([4])", "*xs.take(1)", "*[note(6), *ys]", "*(xs.push(9))"].freeze
  VALUES = ["1", ":s", "xs", "note(2)", "xs.size", "xs.pop", "h", "nil", "\"t\"", "(xs << 0)", "[3]"].freeze
  # 組み込みのメソッドの呼び出し（受け手と名前）
  CORE = ["[5, 6].push", "xs.push", "xs.append", "[5, [6, 7]].first", "[5, [6, 7]].dig", "xs.values_at", "[1, 2].include?", "\"abc\".center", "xs.insert", "h.fetch", "h.key?", "xs.concat", "[1].union",
          "format", "p", "puts", "print", "[3, 4].rotate", "Array.new", "Hash.new", "xs.unshift", "{ a: 2 }.merge", "h.values_at", "\"a-b\".split", "[2, 1].take", "es.push", "nil.push"].freeze

  def initialize(rng)
    @rng = rng
    @defs = Array.new(1 + @rng.rand(3)) { |i| shape(i) }
  end

  def source
    calls = Array.new(5 + @rng.rand(5)) { "begin; #{call}; rescue ArgumentError, TypeError, NoMethodError, IndexError, FrozenError => e; puts e.class#{", e.message" if @rng.rand < 0.5}; end\np xs, es" }
    [*@defs.map { definition(_1) }, HEAD.chomp, *calls].join("\n") + "\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p

  Shape = Struct.new(:name, :owner, :front, :optionals, :rest, :posts, :kind)

  def shape(i)
    rest = chance(0.7)
    Shape.new("m#{i}", pick([nil, nil, "K#{i}", "S#{i}"]), @rng.rand(3), @rng.rand(3), rest, chance(0.3) ? 1 + @rng.rand(2) : 0, pick(%i[plain plain block give pass back forward when]))
  end

  def definition(s)
    names = Array.new(s.front) { "a#{_1}" } + Array.new(s.optionals) { "o#{_1}" } + (s.rest ? ["r"] : []) + Array.new(s.posts) { "z#{_1}" }
    list = names.map { |n| n.start_with?("o") ? "#{n} = #{pick(["10", "note(11)", "[12]"])}" : n == "r" ? "*r" : n }
    seen = "[#{names.join(", ")}]"
    r = s.rest ? "*r" : "*[1, 2]"
    body, block = case s.kind
                  when :plain then [seen, nil]
                  when :block then ["b ? b.call(#{names.first || 0}, #{seen}) : #{seen}", "&b"]
                  when :give then ["block_given? ? yield(#{names.first || 0}, #{r}) : #{seen}", nil]
                  when :pass then [pick(["[4, 5].map(&b)", "[4, 5].first(#{r}, &b)", "{ q: 1 }.map(&b)", "{ q: 1 }.each_with_index(&b)", "[4, 5].count(&b)", "[4, 5, 6].inject(&b)", "[4, 5].each_with_index.map(&b)"]), "&b"]
                  when :back then ["(return #{pick(["1, #{r}", r, "#{r}, 2"])})", nil]
                  when :forward then ["[#{seen}, [0, 1].map { |v| next #{r}, v }]", nil]
                  else ["(case #{names.first || 1} when #{r}, 3 then :in when 1..2, ->(v) { v == [3] } then :range when Integer, #{r} then :int else :out end)", nil]
                  end
    text = "def #{"self." if s.owner&.start_with?("S")}#{s.name}(#{[*list, *block].join(", ")}) = #{body}"
    s.owner ? "class #{s.owner}\n  #{text}\nend" : text
  end

  def arguments(max)
    Array.new(@rng.rand(max + 1)) { chance(0.45) ? pick(SPLATS) : pick(VALUES) }.join(", ")
  end

  def call
    if chance(0.35)
      core = pick(CORE)
      return "p((#{core}(#{arguments(3)})))"
    end
    s = pick(@defs)
    recv = s.owner.nil? ? "" : s.owner.start_with?("S") ? "#{s.owner}." : "#{s.owner}.new."
    block = pick([nil, nil, " { |v, w| [v, w] }", " { |v| v.inspect }", ", &nil"])
    args = arguments(5)
    args = [args, "k: 1"].reject(&:empty?).join(", ") if chance(0.1)
    return "p((#{recv}#{s.name}(#{args})#{block}))" unless block == ", &nil"

    "p((#{recv}#{s.name}(#{[args, "&nil"].reject(&:empty?).join(", ")})))"
  end
end

# `==`・`<=>` は呼ばれるたびに出力するので、比べる順と回数も出力に出る
class CaseProgram
  HEAD = <<~RUBY
    class Eq
      def initialize(v) = @v = v
      def ==(other) = (puts "Eq \#{@v.inspect} \#{other.inspect}"; @v == other)
    end
    class Down
      def initialize(v) = @v = v
      def ==(other) = (@v -= 1; puts "Down \#{@v} \#{other.inspect}"; @v == other)
    end
    class Cmp
      include Comparable
      def initialize(v) = @v = v
      def <=>(other) = (puts "Cmp \#{@v} \#{other.inspect}"; other.is_a?(Integer) ? @v - other : nil)
    end
    def note(v) = (puts "note"; v)
  RUBY
  PATTERNS = ["0", "1", "2", "3", "-1", "1.0", "2.5", "\"a\"", ":a", "nil", "true", "false", "0..2", "1.5..", "\"a\"..\"c\"", "/a/", "Integer", "String", "Eq", "Cmp"].freeze
  VALUES = ["1", "2.5", "\"a\"", ":a", "nil", "true", "7", "Eq.new(1)", "Eq.new(\"a\")", "Eq.new(2.5)", "Eq.new(nil)", "Eq.new(3)", "Down.new(3)", "Down.new(5)", "Cmp.new(0)", "Cmp.new(2)", "Cmp.new(9)"].freeze

  def initialize(rng) = @rng = rng

  def source
    cases = Array.new(2) do |i|
      arms = Array.new(1 + @rng.rand(4)) { |k| "  when #{Array.new(1 + @rng.rand(3)) { pick(PATTERNS) }.join(", ")} then #{pick(["x = #{k}", "puts #{k}", ":r#{k}"])}\n" }
      "def c#{i}(x)\n  r = case #{pick(["x", "note(x)"])}\n#{arms.join}#{"  else :none\n" if @rng.rand < 0.7}  end\n  p r\nend\n"
    end
    HEAD + cases.join + Array.new(6) { "c#{@rng.rand(2)}(#{pick(VALUES)})\n" }.join
  end

  private

  def pick(list) = list[@rng.rand(list.size)]
end

# 書き換えた後が読めるか（読めなければ、意味論では動かない）
def readable?(source)
  SpinelAst.program(source, "splat")
  true
rescue SpinelAst::Unsupported
  false
end

rng = Random.new(opts[:seed])
changed = 0
cases = 0
cut = 0
opts[:count].times do |i|
  source = (i % 4 == 3 ? CaseProgram : SplatProgram).new(rng).source
  rewritten = SourceRewrite.apply(source)
  next if rewritten == source || !readable?(rewritten)

  before, status = output(source)
  next unless status == 0

  changed += 1
  cases += 1 if i % 4 == 3
  after, status = output(rewritten)
  cut += 1 if status == 3
  next if status == 3 ? before.start_with?(after) : status == 0 && before == after

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
  abort "splat-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
abort "splat-check: 比べられたものがありません" if changed == cases || cases.zero?
puts "splat-check: #{opts[:count]} 本を作り、書き換えて動かせた #{changed} 本（`==` を呼ぶ case の #{cases} 本と、途中で対象外になった #{cut} 本を含む）は全部同じ"
