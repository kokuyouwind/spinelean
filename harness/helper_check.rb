# frozen_string_literal: true

# 組み込みのメソッドの呼び出しなどの書き換え（harness/source_rewrite_forms.rb・source_rewrite_dispatch.rb）で、値・評価の順・例外が
# 変わらないかのランダムな差分テスト（docs/decisions/2026-12-24-helper-methods.md）。
#
#   $CRUBY harness/helper_check.rb [--seed N] [--count N]
#
# 書き換える形の呼び出しを、いろいろな受け手と引数で並べたプログラムを作り、書き換えの前と後を CRuby で動かして出力を比べる。
# 引数の式には、出力するもの・受け手を書き換えるものを混ぜる。

require "optparse"
require_relative "ast"
require_relative "rewrite_output"

opts = { seed: 7, count: 800 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class HelperProgram
  HEAD = <<~RUBY
    class Pt
      attr_accessor :x, :y
      def initialize(x, y)
        @x = x
        @y = y
      end
      def add(a, b) = @x + a * b
      def show = [@x, @y]
    end
    def note(v) = (puts "note \#{v.inspect}"; v)
    xs = [3, 1, 2]
    ys = [[1, 2], [3, [4, 5]]]
    h = { a: 1, "b" => 2, 3 => nil }
    d = Hash.new { |t, k| t[k] = [k] }
    e = Hash.new { |t, k| note(k) }
    pt = Pt.new(1, 2)
    i = 1
  RUBY
  KEYS = [":a", "\"b\"", "3", "note(:z)", "9", "nil", "xs.size", "i", "[1]", "-1", "0", "(i += 1)"].freeze
  VALUES = ["1", "nil", "xs", "note(5)", "h", "\"s\"", "xs.pop", "[7, 8]", "(xs << 4)", "2.5", "pt.x", "i"].freeze
  HASHES = ["{ a: 2 }", "{ a: 3, c: 4 }", "h", "{ \"b\" => note(6), 9 => 1 }", "{}", "nil", "[[:a, 1]]"].freeze
  FLOATS = ["2.5", "-2.5", "3.5", "0.5", "-0.5", "1.4999", "7", "-3", "1e20", "0.49999999999999994", "note(4.5)"].freeze
  PLACES = ["xs[0]", "xs[i]", "xs[note(1)]", "h[:a]", "h[note(:q)]", "pt.x", "pt.y", "a", "b", "i", "$g", "(a, b)", "(xs[1], c)", "d[:k]", "e[i]", "(a, *b)"].freeze
  RIGHTS = ["1, 2", "xs[1], xs[0]", "[1, 2, 3]", "note([5, 6])", "ys", "nil", "7", "i, i + 1", "*xs", "*xs, 9", "pt.show", "[[1, 2], 3]", "[1, 2], [3, 4]", "h[:a], xs[i]"].freeze
  BLOCKS = ["{ |k| note(k) }", "{ 0 }", "{ |k| [k, i] }", "{ |k| next 5 if k; 6 }", "{ |k| break 8 }"].freeze
  PROCS = ["proc { |t, k| t[k] = note(k) }", "->(t, k) { [t.size, k] }", "->(t, k) { next 7 if k; 8 }", "proc { 9 }", "nil", "->(k) { k }", "5", "->(*a) { a.size }", "d.default_proc", "Proc.new { |t, k| i }"].freeze
  MERGES = ["{ |k, a, b| [k, a, b] }", "{ |k, a, b| b }", "{ |k, a, b| note(k); a }", "{ |k, a, b| next 1 }", "{ |k, a, b| break k }",
            "{ |k, a, b| h.delete(k); b }", "{ |k, a, b| h[:new] = 1; b }", "{ |k, a, b| h.clear; [a, b] }", "{ |k, a, b| h[k] = 0; h.shift; b }", "{ |k, a, b| h.update({ k => 5 }); a }"].freeze
  PATTERNS = ["Integer", "String", "nil", "Pt", "Float", "Comparable", "true", "xs", "i", "/s/", "1..3", ":a", "Array, Hash", "\"s\"", "note(1)", "Object"].freeze

  def initialize(rng) = @rng = rng

  def source
    lines = Array.new(5 + @rng.rand(5)) { "begin; #{call}; rescue ArgumentError, TypeError, NoMethodError, IndexError, FrozenError, RuntimeError, RangeError, Math::DomainError => err; puts err.class, err.message; end\np xs, h, d, e, i, pt.show" }
    [HEAD.chomp, *lines].join("\n") + "\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]

  def call
    case @rng.rand(18)
    when 0 then "p((#{pick(["h", "xs", "d", "nil", "note(h)"])}.fetch(#{pick(KEYS)}) #{pick(BLOCKS)}))"
    when 1 then "p((#{pick(["h", "d", "note(h)", "{ a: 0 }"])}.#{pick(%w[merge merge! update])}(#{Array.new(1 + @rng.rand(2)) { pick(HASHES) }.join(", ")}) #{pick(MERGES)}))"
    when 2 then "p #{pick(FLOATS)}.round(#{pick(["half: :even", "half: :down", "half: :up", "half: nil", "0, half: :even", "1, half: :up"])})"
    when 3 then "p Integer.sqrt(#{pick(["0", "1", "2", "3", "15", "16", "17", "note(99)", "10**20", "-1", "2**64 - 1"])})"
    when 4 then "p Hash[#{pick(["", "h", "ys", "1, 2", "note(1), 2, 3, xs.pop", "[[1]]", "[[1, 2, 3]]", "[5]", "a: 1", "[]"])}]"
    when 5 then "p((#{pick(["xs", "h", "ys", "\"s\"", "nil", "5", "xs.freeze", ":a", "2.5", "true"])}.clone#{pick(["", "(freeze: true)", "(freeze: false)", "(freeze: nil)"])}).then { |v| [v, v.frozen?] })"
    when 6 then "p((#{pick(["\"a\\nb\\n\"", "\"\"", "\"a\\r\\nb\"", "\"\\n\\nx\""])}.#{pick(["lines(chomp: true)", "each_line(chomp: true) { |l| p l }"])}))"
    when 7, 8, 9
      n = 2 + @rng.rand(2)
      n -= 1 if (rest = @rng.rand < 0.3)
      left = [*Array.new(n) { pick(PLACES) }, *("*#{pick(%w[b c xs[2]])}" if rest)].join(", ")
      @rng.rand < 0.5 ? "#{left} = #{pick(RIGHTS)}; p [a, b, c]" : "p((#{left} = #{pick(RIGHTS)}))"
    when 10 then "p((#{pick(%w[d e])}[#{pick(KEYS)}] #{pick(["", "", "+= [1]", "||= 4", "&&= note(3)", "<< 2"])}))"
    when 11 then "p pt.public_send(#{pick([":add, 2, 3", "\"show\"", ":x", "note(:add), xs.size, 1", "[:x, :y][0]", ":show, 1"])})"
    when 12 then "p pt.method(:#{pick(["add).call(2, 3)", "add).call(1)", "show).call", "add).call(note(1), xs.pop)", "x).call"])}"
    when 15, 16 then "p((#{pick(%w[h d e])}.#{pick(["default_proc = #{pick(PROCS)}", "default = #{pick(["5", "nil", "note(6)"])}"])}).class); p #{pick(%w[h d e])}[#{pick(KEYS)}], h.default, d.default, #{pick(%w[h d e])}.default(#{pick(KEYS)}), h.default_proc.class, e.default_proc.nil?"
    when 13, 14 then "p((case #{pick(VALUES)} #{Array.new(1 + @rng.rand(3)) { |k| "when #{pick(PATTERNS)} then #{pick([k.to_s, "note(#{k})"])} " }.join}#{"else :no " if @rng.rand < 0.7}end))"
    else pick(["xs.push(note(1), k: 2, l: xs.size)", "p [1, 2].product([3, 4]) { |a, b| p [a, b] }", "p \"ab\".match(/(?<q>a)/).named_captures(symbolize_names: true)", "p String.new(\"q\", capacity: 5)", "fail \"stop\"", "fail TypeError, note(\"t\")", "$stdout.puts xs, note(1)", "$stdout.print 1, 2"])
    end
  end
end

# 書き換えた後が読めるか（読めなければ、意味論では動かない）
def readable?(source)
  SpinelAst.program(source, "helper")
  true
rescue SpinelAst::Unsupported
  false
end

rng = Random.new(opts[:seed])
changed = 0
cut = 0
opts[:count].times do |i|
  source = HelperProgram.new(rng).source
  rewritten = SourceRewrite.apply(source)
  next if rewritten == source || !readable?(rewritten)

  before, status = output(source)
  next unless status == 0

  changed += 1
  after, status = output(rewritten)
  cut += 1 if status == 3
  next if status == 3 ? before.start_with?(after) : status == 0 && before == after

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
  abort "helper-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
abort "helper-check: 比べられたものがありません" if changed.zero?
puts "helper-check: #{opts[:count]} 本を作り、書き換えて動かせた #{changed} 本（途中で対象外になった #{cut} 本を含む）は全部同じ"
