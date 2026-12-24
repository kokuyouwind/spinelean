# frozen_string_literal: true

# 組み込みのクラス（String・Array・Hash・Range・Numeric・BasicObject）を継承したクラスの書き換えで、動きが変わらないかのランダムな
# 差分テスト（docs/decisions/2026-12-24-core-bases.md）。
#
#   $CRUBY harness/core_base_check.rb [--seed N] [--count N]
#
# メソッドを定義し直した子クラスと、その値・ふつうの値を組み込みの操作に渡す文を並べたプログラムを作り、書き換えの前と後を CRuby で動かす。
# 書き換えた後が意味論の対象外の印で止まったら、そこまでの出力を比べる。

require "optparse"
require_relative "source_rewrite"
require_relative "rewrite_output"
require_relative "core_base_cases"

opts = { seed: 7, count: 1200 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class CoreBaseProgram
  # 定義し直すメソッドの候補（その1つか2つを選ぶ）
  STRING = ["def ==(o) = o.is_a?(String) && o.size == size", "def to_s = \"<\" + super + \">\"", "def inspect = \"S!\"", "def <=>(o) = o.size <=> size", "def eql?(o) = false", "def +(o) = \"plus\"",
            "def upcase = super + \"!\"", "def [](i) = \"at\#{i}\"", "def hash = 1", "attr_accessor :tag", "alias_method :old, :+", "alias_method :at, :[]", "def shout(n = 2) = upcase * n", "def to_a = [self]",
            "def self.make(x) = new(x)", "def initialize(x) = super(x + \"_\")", "def each_two(*r) = r"].freeze
  ARRAY = ["def ==(o) = o == 1", "def to_a = [:own]", "def inspect = \"A!\"", "def [](i) = i.is_a?(Integer) ? [:at, super] : super", "def []=(i, v)\n    super(i, [v])\n  end", "def dig(*k) = [:dig, k]",
           "def each\n    yield 7\n    self\n  end", "def first = :first", "def to_s = \"arr\"", "def <<(v) = super(v + 1)", "attr_accessor :tag", "attr_writer :tag", "alias_method :old, :[]", "alias_method :put, :push",
           "def map(&b) = super(&b).reverse", "def initialize(*r) = super(r)", "def initialize(n, &b)\n    super(n, &b)\n  end", "def include?(x) = :inc", "def twice(&b) = map(&b) + map(&b)", "def <=>(o) = 1"].freeze
  HASH = ["def [](k) = super(k.to_s)", "def []=(k, v)\n    super(k.to_s, v)\n  end", "def ==(o) = true", "def dig(k, *r) = r.empty? ? self[k.to_s] : self[k.to_s]&.dig(*r)", "def to_a = [[:own, 1]]", "def inspect = \"H!\"",
          "def merge(o) = [:merge, o]", "attr_accessor :tag", "alias_method :get, :fetch", "alias_method :get, :[]", "alias_method :put, :[]=", "def initialize(d = nil, &b)\n    super(&b)\n  end", "def initialize = super(4)",
          "def key?(k) = super(k.to_s)", "def fetch(*a) = super", "def each\n    yield [:e, 1]\n    self\n  end", "def to_h = {z: 1}", "def initialize(n) = super(capacity: n)"].freeze
  VALUES = { "S" => ['S.new("ab")', 'S.new("b")', 'k.new("ab")'], "A" => ["A.new", "A.new([1, 2])", "A[3, 1]", "k.new([2, 1])", "A.new(2) { |i| i * 3 }", "A.new(2)"], "H" => ["H.new", "H.new(5)", "H.new { |h, x| x }", "k.new", "H.new(1).merge({a: 1})"] }.freeze
  PLAIN = { "S" => ['"ab"', '"b"', "nil", "1", ":ab"], "A" => ["[1, 2]", "[]", "1", "nil", "[[1, 2], 3]"], "H" => ["{a: 1}", "{\"a\" => 1}", "{}", "nil"] }.freeze
  # x と y は、子クラスの値かふつうの値
  USES = ["x == y", "x != y", "y == x", "[x] == [y]", "[x, 1].include?(y)", "[y, x].index(x)", "p x", "p x, y", "puts x", "puts \"\#{x}\"", "[x, y].inspect", "x.to_s", "x.inspect", "{x => 1}[y]", "{a: x} == {a: y}", "[x, y].uniq.size",
          "x.class", "x.is_a?(K)", "K === x", "x.dup.class", "x.size", "[*x]", "Array(x)", "x.to_a", "x.first", "x.map { |v| v }", "[[x]].dig(0, 0, 0)", "{q: x}.dig(:q, :a)", "x.dig(0)", "x.dig(:a)", "x.dig(:a, 1)", "x[0]", "x[:a]", "x[\"a\"]",
          "(x[0] = 5; x)", "(x[:a] = 5; x)", "(x[0] ||= 6; x)", "(x[:a] ||= 6; x)", "(x[:a] += 1; x)", "(x.tag = 3; x.tag)", "(x.tag, z = 1, 2; x)", "x.tag", "x.old(0)", "x.old(\"q\")", "x.get(:a)", "x.get(*[:a, 2])", "x.put(8)", "x.put(:b, 8)",
          "x + y", "x << 4", "x <=> y", "[x, y].sort", "[x, y].max", "x.sum", "x.merge({b: 2})", "x.compact", "x.compact.class", "(-x).class", "x.merge({b: 2}).class", "x.to_h", "x.to_h.class", "x.key?(:a)", "x.fetch(:a, 0)", "x.at(1)", "x.shout", "x.shout(1, 2)", "x.each_two(*[1, 2])",
          "x.each { |v| p v }", "case y\n when x then :same\n else :other\n end", "case x\n when K then :k\n else :n\n end", "x.group_by { |v| v }", "x.twice { |v| v }", "x.frozen?", "x.equal?(y)", "x.respond_to?(:tag)", "x.reverse.class", "x.hash == y.hash",
          "x.eql?(y)", "h = {}; h[x] = 1; h", "[x, y].sum(\"\")", "x.join(\"-\")", "[x, [y]].flatten.size", "x.sort_by { |v| v }", "mk(K).size", "K.make(\"z\")", "x.upcase", "x.include?(1)", "x.push(4)", "x.concat(y)", "format(\"%s\", x)", "[x, y].join(\",\")"].freeze

  NUMERIC = ["def <=>(o) = to_f <=> o.to_f", "def ==(o) = to_f == o.to_f", "def +(o) = N.new(to_f + o.to_f)", "def -(o) = N.new(to_f - o.to_f)", "def *(o) = N.new(to_f * o.to_f)", "def /(o) = N.new(to_f / o.to_f)", "def -@ = N.new(-to_f)",
             "def integer? = true", "def to_s = \"n\#{@v}\"", "def abs = super", "def zero? = super", "def floor(*n) = super", "def hash = 3"].freeze
  NUMERIC_USES = ["x + y", "x - y", "x * y", "x / y", "x <=> y", "x == y", "x < y", "x.zero?", "x.nonzero?.class", "x.positive?", "x.negative?", "x.integer?", "x.real?", "x.abs", "x.div(y)", "x % y", "x.divmod(y)", "x.fdiv(y)", "x.floor", "x.round", "x.ceil(1)",
                  "x.is_a?(Numeric)", "Numeric === x", "x.is_a?(Comparable)", "x.is_a?(Integer)", "case x\n when Integer then :i\n when Numeric then :n\n else :o\n end", "-x", "+x", "[x, y].max", "[x, y].sort", "x.between?(y, x)", "x.clamp(x, y)", "1 + x",
                  "Float(x)", "Math.sqrt(x)", "Integer(x)", "[1, 2][x]", "x.finite?", "x.abs2", "x.dup", "x.class", "N < Numeric", "[x, y].sum", "x.truncate", "x.eql?(y)", "x.equal?(x)", "(1..x)", "[1, 2].first(x)"].freeze
  RANGE = ["def each\n    super { |v| yield v * 2 }\n  end", "def to_s = \"r:\#{super}\"", "def size = super.to_s", "def first = :f", "def include?(v) = !super", "def width = self.end - self.begin", "def initialize(a, b = 5) = super(a, b)", "attr_reader :q",
           "def ==(o) = super", "def inspect = \"R!\"", "def begin = super"].freeze
  RANGE_USES = ["x.to_a", "x.map { |v| v }", "x.sum", "x.each { |v| p v }", "x.size", "x.first", "x.first(2)", "x.last", "x.last(2)", "x.min", "x.max", "x.minmax", "x.include?(2)", "x.cover?(2)", "x.cover?(y)", "x === 2", "case 2\n when x then :in\n else :out\n end",
                "x == y", "y == x", "x == (1..3)", "(1..3) == x", "x.eql?(y)", "x.hash == y.hash", "x.is_a?(Range)", "Range === x", "p x", "puts x", "\"\#{x}\"", "[*x]", "a, b = *x\n p a, b", "[1, 2, 3, 4][x]", "\"abcd\"[x]", "x.width", "x.exclude_end?", "x.begin", "x.end",
                "x.count", "x.to_a.size", "x.reduce(:+)", "x.select { |v| v > 1 }", "x.each_slice(2).to_a", "x.reverse_each { |v| p v }", "x.entries", "x.class", "x.member?(3)", "x.each_with_index { |v, i| p [v, i] }", "x.zip([1, 2])", "2.clamp(x)", "{x => 1}[y]"].freeze
  BLANK = ["def hi = 1", "def ==(o) = true", "def show = inspect", "def out = puts(1)", "def bad = rand", "def me = self.class", "def name(x = 2) = x", "attr_accessor :v", "def initialize = @v = 3", "def go = yield", "def top = helper", "def to_s = \"b\"",
           "def class = 9", "def sup = super", "def method_missing(m, *a) = [m, a]", "def k = ::String.new(\"z\")", "def inspect = \"b!\"", "def nil? = :own", "def e(o) = equal?(o)"].freeze
  BLANK_USES = ["x.hi", "x.class", "x.inspect", "x.to_s", "p x", "puts x", "\"\#{x}\"", "[x].inspect", "x == y", "x != y", "!x", "x.equal?(y)", "x.show", "x.out", "x.bad", "x.me", "x.name", "x.v", "(x.v = 4; x.v)", "x.go { 5 }", "x.top", "x.sup", "x.k", "x.e(x)",
                "x.nil?", "x.is_a?(K)", "K === x", "x.respond_to?(:hi)", "x.frozen?", "x.dup", "x.freeze", "x.tap { 1 }", "x.then { 1 }", "x.zork", "x.zork(1, 2)", "{x => 1}", "[x].include?(y)", "x.instance_of?(K)", "case x\n when K then :k\n else :n\n end", "x&.hi",
                "x.itself", "x.object_id.class", "[x, 1].size", "x ? 1 : 2", "x.helper", "x.hash", "x.instance_variable_get(:@v)", "x.send(:hi)", "x.__send__(:hi)"].freeze

  def initialize(rng) = @rng = rng

  def source
    kind = pick(%w[S A H S A H N R B])
    case kind
    when "N" then program("N", "Numeric", ["def initialize(v) = @v = v", "def to_f = @v.to_f", "def inspect = \"N(\#{@v})\"", *some(NUMERIC, 6)], NUMERIC_USES, ["N.new(2)", "N.new(-3)", "N.new(1.5)", "N.new(0)"], ["2", "0.5", "N.new(2)"])
    when "R" then program("R", "Range", some(RANGE, 2), RANGE_USES, ["R.new(1, 3)", "R.new(1, 3)", "R.new(1, 4, true)", "R.new(2, 2)"], ["(1..3)", "(1...4)", "R.new(1, 3)", "2"])
    when "B" then program("B", "BasicObject", some(BLANK, 4), BLANK_USES, ["B.new"], ["1", "nil", "\"s\"", "B.new"])
    else
      up, list = { "S" => ["String", STRING], "A" => ["Array", ARRAY], "H" => ["Hash", HASH] }[kind]
      program(kind, up, some(list, 1 + @rng.rand(3)), USES, VALUES[kind], PLAIN[kind] + VALUES[kind])
    end
  end

  private

  def pick(list) = list[@rng.rand(list.size)]
  # 同じ名前の定義は1つだけにする
  def some(list, n) = list.shuffle(random: @rng).first(n).uniq { |d| d[/\A(?:def|alias_method|attr_\w+) :?([^\s(,]+)/, 1] }

  def program(k, up, defs, uses, values, others)
    sub = @rng.rand < 0.4
    top = "class #{k} < #{up}\n#{defs.map { "  #{_1}\n" }.join}end\n"
    top += "class T < #{k}\n#{"  def more = 1\n" if @rng.rand < 0.5}end\n" if sub
    top = "def helper = 1\n#{top}def mk(k) = k.new\n"
    kind = -> { sub && @rng.rand < 0.4 ? "T" : k }
    # 1本の中の値と使い方は少なくする。対象外で早く止まると、後が比べられない
    body = Array.new(3) do
      use = pick(uses)
      x = @rng.rand < 0.8 ? pick(values) : pick(others)
      y = pick(others)
      x, y = [x, y].map { |v| v.gsub(/\b#{k}\b/) { kind.call }.gsub(/\bk\b/) { "k" } }
      "begin\n k = #{kind.call}\n x = #{x}\n y = #{y}\n #{use.include?("\n p ") ? use.gsub(/\bK\b/) { kind.call } : result(use.gsub(/\bK\b/) { kind.call })}\nrescue NoMethodError, NameError, TypeError, ArgumentError, ZeroDivisionError, IndexError => e\n puts e.class\nend\n"
    end
    top + body.join
  end

  def result(use) = use.start_with?("puts ") || use.start_with?("p ") ? use : "r = (#{use})\n #{@rng.rand < 0.5 ? "p r" : "p [r]"}"
end

# 書き換える前と後の違い。同じか、後が対象外で止まるまで同じなら nil
def difference(source, rewritten, before)
  after, status = output(rewritten)
  return if (status == 0 && before == after) || (status == 3 && before.start_with?(after))

  "#{source}\n--- 書き換えた後\n#{rewritten}\n--- 前\n#{before}\n--- 後（終了ステータス #{status}）\n#{after}"
end

CORE_BASE_CASES.each_with_index do |source, i|
  before, status = output(source)
  abort "core-base-check: 決まったプログラム #{i} が CRuby で動きません\n#{source}\n#{before}" unless status == 0

  rewritten = SourceRewrite.apply(source)
  found = rewritten == source ? nil : difference(source, rewritten, before)
  abort "#{found}\ncore-base-check: 決まったプログラム #{i} で違う出力になりました" if found
end

rng = Random.new(opts[:seed])
changed = 0
opts[:count].times do |i|
  source = CoreBaseProgram.new(rng).source
  next unless Prism.parse(source).success?

  rewritten = SourceRewrite.apply(source)
  # 書き換えなかったもの（親が組み込みのまま）
  next if rewritten == source || rewritten.match?(/class \w+ < (?:String|Array|Hash|Range|Numeric|BasicObject)\b/)

  before, status = output(source)
  next unless status == 0

  changed += 1
  found = difference(source, rewritten, before) or next
  puts found
  abort "core-base-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
abort "core-base-check: 比べられたものが少なすぎます（#{changed} 本）" if changed < opts[:count] / 10
puts "core-base-check: #{opts[:count]} 本を作り、書き換えて動かせた #{changed} 本は、対象外で止まるまで全部同じ（ほかに、決まった #{CORE_BASE_CASES.size} 本も同じ）"
