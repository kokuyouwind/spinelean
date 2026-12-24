# frozen_string_literal: true

# 数でない値の sum・例外の name・オブジェクトを渡す format・制御文字の chr（harness/source_rewrite_value_ops.rb）と、キーを同一性で比べる
# Hash（harness/source_rewrite_identity_hash.rb）の書き換えで、値・評価の順・例外が変わらないかのランダムな差分テスト
# （docs/decisions/2026-12-24-value-ops.md）。
#
#   $CRUBY harness/value_ops_check.rb [--seed N] [--count N] [--semantics N]
#
# 書き換えの前と後を CRuby で動かして出力を比べ、呼び出しが1つだけのプログラムは意味論でも動かして CRuby と比べる。

require "optparse"
require "etc"
require "fileutils"
require "json"
require_relative "ast"
require_relative "rewrite_output"
require_relative "runners"

opts = { seed: 7, count: 600, semantics: 160 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
  o.on("--semantics N", Integer) { opts[:semantics] = _1 }
end.parse!

class ValueOpsProgram
  # 呼び出しの種類ごとに使う定義
  VALUES = <<~'RUBY'
    class V
      attr_reader :n
      def initialize(n) = @n = n
      def +(o) = V.new(@n + o.n)
      def to_s = "v#{@n}"
      def inspect = "V(#{@n})"
    end
    def note(v) = (puts "note #{v.inspect}"; v)
    v = V.new(3)
    h = { a: 1, b: v, "c" => 2 }
  RUBY
  DEFAULTS = <<~'RUBY'
    class W
      attr_reader :a, :b, :c
      def initialize(a, b = twice(a), c = [b, twice(1)])
        @a = a
        @b = b
        @c = c
      end
      def twice(x) = (puts "twice"; x * 2)
    end
  RUBY
  IDENTITY = <<~'RUBY'
    S = Struct.new(:x)
    k1 = S.new(1)
    k2 = S.new(1)
    ids = {}.compare_by_identity
    cnt = Hash.new(0).compare_by_identity
    lst = Hash.new { |t, k| t[k] = [1] }.compare_by_identity
  RUBY
  CLAMPS = <<~'RUBY'
    class C
      include Comparable
      attr_reader :n
      def initialize(n) = @n = n
      def <=>(o) = o.is_a?(C) ? @n <=> o.n : nil
    end
    def c(n) = (puts "c #{n}"; C.new(n))
  RUBY
  NUMBERS = ["1", "-3", "2.5", "0.1", "0.2", "1e100", "-1e100", "-0.0", "Rational(1, 3)", "Rational(5, 2)", "Float::INFINITY", "7"].freeze
  OTHERS = ["\"a\"", "[1]", "nil", "v", "V.new(4)", "[]", "Complex(1, 2)", ":s", "{}"].freeze
  FORMATS = ["%s", "%p", "%-6s|", "%6p|", "%d", "%.2f", "%05.1f", "%c", "%3c|", "%%", "%x", "%s-%s", "%.2s", "%+d", "a"].freeze
  NAMED = ["%<a>d", "%{b}", "%<b>s|", "%-5<b>s|", "%<a>05.1f", "%{z}", "%<z>s", "%%", "x"].freeze
  KEYS = ["k1", "k2", "S.new(1)", ":k", "nil", "7"].freeze

  def initialize(rng) = @rng = rng

  def source(calls = 4 + @rng.rand(5))
    head, call = pick([[VALUES, :value_call], [VALUES, :value_call], [VALUES, :value_call], [DEFAULTS, :default_call], [IDENTITY, :identity], [CLAMPS, :clamp_call]])
    lines = Array.new(calls) { "begin; #{send(call)}; rescue ArgumentError, TypeError, NameError, RangeError, KeyError => err; puts err.class, err.message; end" }
    [head.chomp, *lines].join("\n") + "\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]

  def value = pick(@rng.rand(3).zero? ? OTHERS : NUMBERS)

  def list = "[#{Array.new(@rng.rand(5)) { value }.join(", ")}]"

  def value_call
    case @rng.rand(7)
    when 0 then "p #{list}.sum#{"(#{value})" if @rng.rand(2).zero?}"
    when 1 then "p #{list}.sum#{"(#{value})" if @rng.rand(2).zero?} { |x| #{pick(["x", "note(x)", "[x]", "x.to_s", "break x"])} }"
    when 2 then "p (#{pick(["1..3", "1..0", "1...4"])}).sum(#{pick(NUMBERS)}) { |x| #{pick(["x", "x / 4.0", "x.to_s.size"])} }"
    when 3 then "p #{Array.new(1 + @rng.rand(3)) { pick(FORMATS) }.join(" ").inspect} % [#{Array.new(@rng.rand(5)) { value }.join(", ")}]"
    when 4 then "p #{pick(["format(", "sprintf("])}#{(Array.new(1 + @rng.rand(2)) { pick(FORMATS) }.join).inspect}, #{Array.new(1 + @rng.rand(3)) { value }.join(", ")})"
    when 5 then "p #{Array.new(1 + @rng.rand(3)) { pick(NAMED) }.join(" ").inspect} % h"
    else "begin; #{pick(["nil.upcase", "v.size", "3.first", "h.push(1)"])}; rescue NameError => e; p e.name; end"
    end
  end

  def default_call = "w = W.new(#{Array.new(1 + @rng.rand(3)) { pick(NUMBERS) }.join(", ")}); p w.a, w.b, w.c"

  def clamp_call
    a, b = [pick(["", "c(1)", "c(3)", "c(6)"]), pick(["", "c(4)", "c(6)", "c(2)"])]
    a = "c(2)" if a.empty? && b.empty?
    "p #{pick(["c(0)", "c(3)", "c(9)"])}.clamp(#{a}#{pick([".."] * 4 + ["..."])}#{b}).n"
  end

  def identity
    t = pick(%w[ids ids ids cnt lst])
    Array.new(2 + @rng.rand(5)) do
      pick([t == "cnt" ? "#{t}[#{pick(KEYS)}] += 1" : "#{t}[#{pick(KEYS)}] = #{pick(NUMBERS)}", "p #{t}[#{pick(KEYS)}]", "p #{t}.size, #{t}.keys", "p #{t}.delete(#{pick(KEYS)})", "p #{t}.key?(#{pick(KEYS)})",
            "#{t}.each { |a, b| p a, b }", "p #{t}.values, #{t}.empty?", "p #{t}.slice(k1, k2, :k).size"])
    end.join("; ")
  end
end

rng = Random.new(opts[:seed])
changed = 0
cut = 0
opts[:count].times do |i|
  source = ValueOpsProgram.new(rng).source
  rewritten = SourceRewrite.apply(source)
  next if rewritten == source

  before, status = output(source)
  next unless status == 0

  changed += 1
  after, status = output(rewritten)
  cut += 1 if status == 3
  next if status == 3 ? before.start_with?(after) : status == 0 && before == after

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
  abort "value-ops-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
abort "value-ops-check: 比べられたものがありません" if changed.zero?
puts "value-ops-check: #{opts[:count]} 本を作り、書き換えて動かせた #{changed} 本（途中で対象外になった #{cut} 本を含む）は全部同じ"

dir = File.join(ROOT, "build", "value-ops-check", opts[:seed].to_s)
FileUtils.mkdir_p(dir)
queue = Queue.new
opts[:semantics].times { |i| queue << [i, ValueOpsProgram.new(rng).source(1)] }
same = Queue.new
bad = Queue.new
Array.new([Etc.nprocessors, 4].min) do
  Thread.new do
    until queue.empty?
      i, source = queue.pop(true) rescue break
      src = File.join(dir, "case#{i}.rb")
      File.write(src, source)
      json = begin
        JSON.generate(SpinelAst.program(source, src))
      rescue SpinelAst::Unsupported
        next
      end
      lean = run_lean(json, "cruby", timeout: 20)
      next if %w[LeanOutOfModel LeanOutOfFuel].include?(lean.exc)

      cruby = run_cruby(src, timeout: 20)
      cruby.stdout == lean.stdout && cruby.status == lean.status && cruby.exc == lean.exc ? same << i : bad << "#{src}\n  CRuby  #{cruby.show}\n  意味論 #{lean.show}"
    end
  end
end.each(&:join)
abort [*Array.new(bad.size) { bad.pop }, "value-ops-check: 意味論が CRuby と違う結果になりました（--seed #{opts[:seed]}）"].join("\n") unless bad.empty?
abort "value-ops-check: 意味論と比べられたものが少なすぎます（#{same.size} / #{opts[:semantics]} 本）" if same.size < opts[:semantics] / 4
puts "value-ops-check: 呼び出しが1つの #{opts[:semantics]} 本のうち、読めて意味論で定まる #{same.size} 本は CRuby と全部同じ"
