# frozen_string_literal: true

# 組み込みのメソッドに渡すキーワード引数の書き換え（harness/source_rewrite_builtin_keywords.rb）で、値・例外が変わらないかの
# ランダムな差分テスト（docs/decisions/2026-12-24-builtin-keywords.md）。
#
#   $CRUBY harness/builtin_keyword_check.rb [--seed N] [--count N]
#
# 1. キーワードを Hash の引数にしてよいとした組み込みのメソッドの表を、組み込みの値の全部のメソッドで確かめる（`k: 1` を渡した結果と `{k: 1}` を渡した結果が同じ）
# 2. round(half:)・lines(chomp:) などの呼び出しを並べたプログラムを作り、書き換えの前と後を CRuby で動かして、出力が同じかを比べる

require "optparse"
require "stringio"
require_relative "ast"
require_relative "rewrite_output"

opts = { seed: 11, count: 400 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

# m を呼んだ結果。同じかどうかを比べられる形にする
def outcome(make, name, args, keyword)
  recv = make.call
  v = keyword ? recv.__send__(name, *args, zz: 1) : recv.__send__(name, *args, { zz: 1 })
  v = v.first(5) if v.is_a?(Enumerator) && v.size.nil?
  [recv, v].inspect.gsub(/0x\h+/, "0x")
rescue StandardError, NotImplementedError => e
  "#{e.class}: #{e.message.gsub(/0x\h+/, "0x")}"
end

def table_problems
  makers = [-> { [3, 1, 2] }, -> { { a: 1 } }, -> { +"ab\nc" }, -> { :ab }, -> { 5 }, -> { 2.5 }, -> { Rational(5, 2) }, -> { (1..4) }, -> { "ab".match(/a/) }, -> { nil }]
  makers.flat_map do |make|
    # freeze・cycle などは引数があれば例外になる
    make.call.public_methods.select { SourceRewrite::BuiltinKeywordPass::HASHES[_1] }.flat_map do |name|
      [[], [1], [1, 2]].filter_map do |args|
        a, b = [true, false].map { outcome(make, name, args, _1) }
        "#{make.call.class}##{name}(#{(args + ["zz: 1"]).join(", ")}): #{a} / #{b}" if a != b
      end
    end
  end
end

class KeywordProgram
  FLOATS = %w[0.5 1.5 2.5 -0.5 -2.5 2.675 1.005 -0.045 0.25 -1.25 1e15 123456.785 5e-7 0.0 -0.0 1e22 4503599627370497.5 -0.04 1e-20 Float::NAN Float::INFINITY].freeze
  HALVES = [":even", ":even", ":down", ":down", ":up", "nil", "\"even\"", "\"DOWN\"", ":odd", "3", "note(:even)"].freeze
  TEXTS = ["\"a\\nb\\r\\n\"", "\"a\\r\"", "\"\"", "\"x,y,,z,\"", "\"\\n\\nq\"", "\"é\\nz\\r\\r\\n\"", "note(\"k\\nl\")"].freeze
  SEPS = ["", "", "\",\", ", "\"\\n\", ", "\"y,\", ", "\"\\r\\n\", ", "nil, "].freeze
  FLAGS = %w[true true false nil 1 note(true)].freeze

  def initialize(rng) = @rng = rng

  def source
    shape = pick(["keyword_init: true", "keyword_init: true", "keyword_init: false", ""])
    head = "S = Struct.new(:a, :b#{", #{shape}" unless shape.empty?})"
    lines = Array.new(12) { "begin; #{line}; rescue ArgumentError, TypeError, NoMethodError, FloatDomainError, FrozenError, EOFError, ZeroDivisionError => err; p err.class, err.message; end" }
    (["require \"stringio\"", "def note(v) = (puts \"note \#{v.inspect}\"; v)", "xs = [1, 2]", "h = { k: 1 }", "e = {}", "n = nil", "o = { half: :even }", "b = { b: 4 }", "r = 2.5", head] + lines).join("\n") + "\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]

  def number
    case @rng.rand(4)
    when 0 then (@rng.rand(2001) - 1000).to_s
    when 1 then pick(FLOATS)
    when 2 then ((@rng.rand(200_001) - 100_000) / pick([8.0, 10.0, 100.0, 1000.0, 2e7])).to_s
    else "Rational(#{@rng.rand(2001) - 1000}, #{pick([2, 4, 20, 200, 7])})"
    end
  end

  def line
    case @rng.rand(15)
    when 0..4 then "p((#{number}).round(#{"#{@rng.rand(-3..17)}, " if @rng.rand < 0.7}half: #{pick(HALVES)}))"
    when 5 then "p #{pick(TEXTS)}.lines(#{pick(SEPS)}chomp: #{pick(FLAGS)})"
    when 6 then "p(#{pick(TEXTS)}.each_line(#{pick(SEPS)}chomp: #{pick(FLAGS)}) { |l| p l })"
    when 7 then "io = StringIO.new(#{pick(TEXTS)}); p io.gets(chomp: #{pick(FLAGS)}), io.#{pick(%w[readline readlines gets])}(#{pick(["", "\",\", "])}chomp: #{pick(FLAGS)})"
    when 8 then "x = #{pick(["[1, [2]]", "[3].freeze", "+\"s\"", "{ a: 1 }.freeze", "7", "nil", ":q", "2.5"])}; y = x.clone(#{pick(["", "freeze: true", "freeze: false", "freeze: nil", "freeze: 2"])}); p y, y.frozen?, y.equal?(x)"
    when 9 then "p \"abcdef\".#{pick(["unpack1(\"a2\"", "unpack(\"C*\"", "unpack(\"a x a\""])}, offset: #{pick(%w[0 2 6 7 -1 note(1)])})"
    when 10
      "#{pick(["p xs.push", "p xs.first", "p [2, 3].sum", "p [[1, 2]].flatten", "p 7.gcd", "p xs.unshift", "p e.merge", "p xs.index", "p 6.digits", "p"])}(#{pick(["", "", "note(2), ", "1, "])}#{pick(["**h", "**e", "**n", "**{}", "**e, **h", "z: note(1)", "**h, z: 2", "\"s\" => 3"])})"
    when 11 then "p S.new(#{pick(["a: 1, b: 2", "b: note(1), a: note(2)", "b: 3", "**b", "a: note(0), **b", "z: 1", "z: 1, y: 2, a: 3", "h", "b", "7", "", "1, 2", "1, b: 2", "**e"])})"
    when 12
      "p #{pick(%w[Rational Complex])}(#{pick(['"1/3"', '" -2.5e1 "', '"x"', '"1/0"', '"nan"', '"1+2i"', '""', "nil", "[1]", ":s", "0.5", "note(3)", '"12x"', '"-1.5-i"', '"3"', '"4/2z"'])}#{pick(["", "", ", 2", ", nil", ", 0", ", 0.5"])}#{pick([", exception: true", ", exception: false", ", exception: false", ""])})"
    when 13 then "p #{pick(["r", "5", "n", "Rational(5, 2)", "-2.5"])}.round(#{pick(["", "", "1, "])}#{pick(["**o", "**e", "foo: 1", "half: :even, foo: 2", "**o, foo: 1, bar: 2", "half: :down, **e"])})"
    else "p format(\"#{pick(["%<a>05d", "%-6<b>s|", "%{a}%%", "%<b>-7.2s|", "%5{b}|", "%+<a>.2f", "%{a}/%{b}"])} %<a>x\", #{pick(["a: 12, b: \"wxyz\"", "b: note(\"q\"), a: note(9)", "a: 3, b: :s, c: note(0)"])})"
    end
  end
end

bad = table_problems
bad.first(10).each { puts "builtin-keyword-check: 表の誤り #{_1}" }
exit 1 unless bad.empty?

rng = Random.new(opts[:seed])
changed = stopped = 0
opts[:count].times do |i|
  source = KeywordProgram.new(rng).source
  rewritten = SourceRewrite.apply(source)
  next if rewritten == source

  changed += 1
  before, status = output(source)
  after, status_after = output(rewritten)
  # 意味論の対象外の印に当たったら、そこまでの出力を比べる
  if status_after == 3
    stopped += 1
    next if before.start_with?(after)
  elsif before == after && status == status_after
    next
  end
  puts "builtin-keyword-check: 書き換えると結果が変わりました（seed #{opts[:seed]}、#{i} 本目）", source, "--- 前", before, "--- 後", after
  exit 1
end
abort "builtin-keyword-check: 書き換えたプログラムがありません" if changed.zero?
puts "builtin-keyword-check: ok（seed #{opts[:seed]}、#{opts[:count]} 本のうち #{changed} 本を書き換えて同じ結果。#{stopped} 本は意味論の対象外の印まで）"
