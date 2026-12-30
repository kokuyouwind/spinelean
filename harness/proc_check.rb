# frozen_string_literal: true

# ブロック・proc・lambda の引数の書き換え（harness/source_rewrite_procs.rb）で、引数に入る値・評価の順・例外が変わらないかの
# ランダムな差分テスト（docs/decisions/2026-12-24-proc-parameters.md・2026-12-24-proc-keywords.md）。
#
#   $CRUBY harness/proc_check.rb [--seed N] [--count N]
#
# いろいろな形の引数を持つ Proc とブロックを、`f.call`・`yield`・組み込みのメソッドから呼ぶプログラムを作り、書き換えの前と後を
# CRuby で動かして、出力が同じかを比べる。

require "optparse"
require_relative "ast"
require_relative "rewrite_output"
require_relative "runners"

opts = { seed: 11, count: 800 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class ProcProgram
  HEAD = <<~RUBY
    def note(v) = (puts "note \#{v.inspect}"; v)
    xs = [1, [2, 3], [4, 5, 6], []]
    h = { a: 1, b: [2, 3] }
    none = {}
    some = { j: 5 }
  RUBY
  VALUES = ["1", ":s", "nil", "[7, 8]", "[9]", "[]", "[1, [2, 3], 4]", "note(2)", "note([3, 4])", "\"t\"", "h", "[[5, 6]]"].freeze
  SPLATS = ["*xs", "*[1, 2]", "*nil", "*note([4])"].freeze
  KEYWORDS = ["k: 31", "k: note(32), j: note(33)", "j: 34, k: 35", "z: 36", "z: 37, k: 38", "**{}", "**{ k: 39 }", "**none", "**some", "k: 40, **none", "**some, j: 41", "\"q\" => 42", "x: 43"].freeze
  # 組み込みのメソッド（受け手と名前）
  CORE = ["xs.map", "xs.each", "xs.select", "xs.each_with_index", "xs.flat_map", "xs.each_with_object([])", "[3, 4].inject", "[3, 4].inject(1)", "h.map", "h.each", "h.select", "h.reject", "h.any?", "h.to_a.each",
          "h.each_with_index", "xs.each_with_index.map", "xs.each_with_index.select", "h.each_with_index.map", "xs.each_slice(2)", "3.times", "xs.count", "h.count", "h.transform_values", "h.group_by", "h.each_value",
          "xs.map.with_index", "xs.partition", "h.delete_if", "h.filter_map", "xs.sort_by { |v| v.to_s }.map", "\"ab\".each_char", "[[1, 2]].each_with_index.count", "h.min_by", "xs.zip([1]).each"].freeze

  def initialize(rng) = @rng = rng

  def source
    parts = Array.new(3 + @rng.rand(3)) { |i| send(pick(%i[variable variable method method returned nested core core shadow definition kept_block]), i) }
    [HEAD.chomp, *parts, "p xs, h"].join("\n") + "\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p

  # 引数の並びの文面と、本体で見せる名前。block は `&b` を持つか
  def shape(block: false)
    names = []
    name = ->(c) { names << (chance(0.1) && !names.include?("x") ? "x" : "#{c}#{names.size}"); names.last }
    required = -> { chance(0.15) ? "(#{name.("d")}, #{pick([-> { name.("e") }, -> { "*#{name.("e")}" }, -> { "(#{name.("e")}, #{name.("f")})" }]).call})" : name.("a") }
    lead = Array.new(@rng.rand(3)) { required.call }
    optionals = Array.new(@rng.rand(3)) { "#{name.("o")} = #{pick(["10", "note(11)", "[12]", names.empty? ? "13" : names.first])}" }
    optionals.map! { |o| o.sub(/\A(\w+) = \1\z/, '\1 = 14') }
    rest = pick([[], [], ["*#{name.("r")}"], ["*"]]).tap { |r| names.pop if r != ["*#{names.last}"] && names.last&.start_with?("r") }
    names.delete("x") if rest.empty? || rest == ["*"] unless [*lead, *optionals].join(" ").match?(/\bx\b/)
    posts = optionals.empty? && rest.empty? || chance(0.6) ? [] : Array.new(1 + @rng.rand(2)) { required.call }
    list = [*lead, *optionals, *rest, *posts, *keywords(names)]
    list << "&b" if block
    [list.join(", "), names]
  end

  # キーワード引数。渡す側（KEYWORDS）と同じ名前を使う。たまに外側の変数 x と同じ名前
  def keywords(names)
    return [] unless chance(0.4)

    list = %w[k j].select { chance(0.6) }.map { |k| chance(0.35) ? "#{k}:" : "#{k}: #{pick(["20", "note(21)", "[22]", names.first || "23"])}" }
    list << "x: 24" if chance(0.1) && !names.include?("x")
    names.concat(list.map { _1[/\A\w+/] })
    list << pick(["**w", "**w", "**"]) if chance(0.3)
    names << "w" if list.last == "**w"
    list.empty? && chance(0.3) ? ["**nil"] : list
  end

  def body(names, block: false)
    seen = "[#{names.join(", ")}]"
    seen = "[#{seen}, b.nil? ? 0 : b.call(#{names.first || 1})]" if block
    "puts \"got \#{#{seen}.inspect}\"; #{pick([seen, seen, names.first || "nil", "(next #{seen} if #{names.first || "true"}; :end)", "#{names.first || "z"} = 5; #{seen}"])}"
  end

  def literal(block: false)
    list, names = shape(block:)
    b = body(names, block:)
    # do … end の本体に rescue を書く形
    b = "#{b}\nrescue ArgumentError => e\n  puts e.class\n" if chance(0.1)
    kind = b.include?("\n") ? 1 : @rng.rand(3)
    case kind
    when 0 then "proc { |#{list}| #{b} }"
    when 1 then "#{pick(%w[proc lambda])} do |#{list}|\n#{b} end"
    else "->(#{list}) { #{b} }"
    end
  end

  def block_text(block: false)
    list, names = shape(block:)
    chance(0.1) ? "{ #{body([])} }" : "{ |#{list}| #{body(names, block:)} }"
  end

  def arguments(splat: true)
    list = Array.new(@rng.rand(4)) { splat && chance(0.12) ? pick(SPLATS) : pick(VALUES) }
    list << pick(KEYWORDS) if chance(0.35)
    list.join(", ")
  end

  def tried(text) = "begin; p((#{text})); rescue ArgumentError, NoMethodError, TypeError, LocalJumpError => e; puts e.class, e.message; end"

  def calls(f, block: false)
    Array.new(1 + @rng.rand(3)) do
      args = arguments
      text = pick(["#{f}.call(#{args})", "#{f}.(#{args})", "#{f}[#{args}]"])
      text = "#{f}.call(#{args}) { |v| [:blk, v] }" if block && chance(0.6)
      tried(text)
    end
  end

  # 変数に入れた Proc。`x` は、外側の変数と同じ名前の引数を試すため
  def variable(i)
    block = chance(0.25)
    f = "f#{i}"
    uses = calls(f, block:)
    uses << tried("#{f}.arity") << tried("#{f}.lambda?") if chance(0.3)
    uses << tried("#{pick(["xs.map", "h.map", "xs.each_with_index", "xs.count"])}(&#{f})") if chance(0.3)
    ["x = 1", "#{f} = #{literal(block:)}", *uses, "p x"].join("\n")
  end

  # メソッドの中から見えない変数を、値に替える
  def bound(args) = args.gsub("**none", "**{}").gsub("**some", "**{ j: 5 }").gsub(/\b(?:xs|h)\b/, "[1, 2]")

  # yield か b.call で値を渡すメソッド
  def method(i)
    given = chance(0.4)
    sites = Array.new(1 + @rng.rand(2)) { given && chance(0.6) ? "b.call(#{arguments.then { bound(_1) }})" : "yield(#{arguments.then { bound(_1) }})" }
    text = "def m#{i}#{"(&b)" if given} = [#{sites.join(", ")}#{", block_given?" if chance(0.3)}]"
    text = "def m#{i}#{"(&b)" if given}\n  g = proc { #{sites[0]} }\n  g.call\nend" if chance(0.2)
    uses = Array.new(1 + @rng.rand(2)) { tried("m#{i} #{block_text}") }
    uses << tried("m#{i}") if chance(0.2)
    [text, "x = 1", *uses, "p x"].join("\n")
  end

  # メソッドが作って返す Proc と、引数で受け取る Proc
  def returned(i)
    ["def k#{i}(x) = #{literal.tr("\n", ";")}", "def u#{i}(f) = f.call(#{arguments.then { bound(_1) }})", "g#{i} = k#{i}(3)", *calls("g#{i}"), tried("u#{i}(k#{i}(4))"), tried("u#{i}(#{literal})")].join("\n")
  end

  # 受け手のクラスが文面から決まらない呼び出しと、後ろの必須の引数・分解する引数を持つ def
  def definition(i)
    list, names = shape
    list, names = shape while list.include?("**nil") || list.include?("**w") || list.match?(/\b[kjx]:/)
    text = "class D#{i}\n  def m#{i}d(#{list})#{" = (" if (short = chance(0.5))}\n    puts \"got\"#{" ;" if short} [#{names.join(", ")}]\n  #{short ? ")" : "end"}\nend"
    [text, *Array.new(2) { tried("[D#{i}, D#{i}][0].new.m#{i}d(#{arguments(splat: chance(0.3)).gsub(/(?:, )?(?:\w+: |\*\*|"q" =>).*/, "")})") }].join("\n")
  end

  # `&b` を受け取るクラスの関数
  def kept_block(i)
    opt = pick(["", ", o = 5", ", o = note(6)", ", *r", ", k: 7"])
    seen = opt[/\w+/] || "nil"
    text = "class E#{i}\n  def self.f#{i}e(a#{opt}, &b) = [a, #{seen}, b.nil?, b && b.call(#{arguments(splat: false).then { bound(_1) }})]\n  def self.g#{i}e(&b) = f#{i}e(note(8), &b)\nend"
    more = { ", o = 5" => ", 9", ", o = note(6)" => ", note(9)", ", *r" => ", 9, 10", ", k: 7" => ", k: note(9)" }[opt]
    [text, "x = 1", tried("E#{i}.f#{i}e(1#{more if chance(0.5)}) #{block_text if chance(0.8)}"), tried("E#{i}.g#{i}e #{block_text}"), tried("E#{i}.f#{i}e(note(1), &nil)"), "p x"].join("\n")
  end

  # Proc の中の Proc
  def nested(i)
    list, names = shape
    ["n#{i} = proc { |#{list}| q = #{literal}; [#{names.join(", ")}, (q.call(#{arguments(splat: false)}) rescue :err)] }", *calls("n#{i}")].join("\n")
  end

  def core(_) = tried("#{pick(CORE)} #{chance(0.1) ? block_text(block: true) : block_text}")

  def shadow(i) = "x = 1\n#{tried("xs.map { |v; x| w = x; x = v; [w, x, [2].map { |z; v| v = z; [v, x] }] }")}\n#{tried("[1, 2].map { it + #{i} }")}\n#{tried("[[1, 2]].map(&#{literal})")}\np x"
end

# 書き換えた後が読めるか（読めなければ、意味論では動かない）
def readable?(source)
  SpinelAst.program(source, "proc")
  true
rescue SpinelAst::Unsupported
  false
end

# 意味論がどちらのモードでも対象外で止めるか
def stops?(source)
  json = JSON.generate(SpinelAst.program(source, "proc"), max_nesting: 0)
  %w[cruby spinel].all? { |mode| run_lean(json, mode).exc == "LeanOutOfModel" }
end

# `f.call(*xs, k: 1)` で数が合わないとき、CRuby は `&b` などのない単純なラムダでだけ、キーワードを数えずに given を1つ少なく言う。
# 書き換えで `&b` が消えるとこの数だけが変わる。意味論はこの形を対象外で止めるので、読めないか、意味論が対象外で止まる文面で、
# この違いだけなら同じとみなす。
# 違ってよい行は、この形の呼び出しの数まで（呼び出しは1行に1つ）
def same_but_given?(before, after, source, rewritten)
  calls = source.lines.count { _1.match?(/\bf\d+(?:\.call\(|\.\(|\[).*\*.*\w: /) }
  return false if calls.zero? || (readable?(rewritten) && !stops?(rewritten))

  a, b = [before, after].map(&:lines)
  a.size == b.size && a.zip(b).count { |x, y| x != y } <= calls && a.zip(b).all? do |x, y|
    given = [x, y].map { |l| l[/\Awrong number of arguments \(given (\d+),/, 1].to_i }
    x == y || (given[0] == given[1] + 1 && x.sub(/given \d+/, "") == y.sub(/given \d+/, ""))
  end
end

# 引数のない lambda の given（f をほかのメソッドに渡すと、行き先を追わない読み方になる）
FOUND = [<<~'RUBY'].freeze
  f1 = ->() { puts "got"; (next [] if true; :end) }
  begin; p f1.(*nil, [7, 8], z: 36); rescue ArgumentError => e; puts e.message; end
  def kept(x) = [x].size
  p kept(f1)
RUBY

rng = Random.new(opts[:seed])
changed = 0
unread = 0
cut = 0
opts[:count].times do |i|
  source = FOUND[i] || ProcProgram.new(rng).source
  next unless Prism.parse(source).success?

  rewritten = SourceRewrite.apply(source)
  next if rewritten == source

  before, status = output(source)
  next unless status == 0

  changed += 1
  unread += 1 unless readable?(rewritten)
  after, status = output(rewritten)
  cut += 1 if status == 3
  next if status == 3 ? before.start_with?(after) : status == 0 && (before == after || same_but_given?(before, after, source, rewritten))

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
  abort "proc-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
abort "proc-check: 比べられたものがありません" if changed.zero? || unread == changed
puts "proc-check: #{opts[:count]} 本を作り、書き換えて動かせた #{changed} 本（まだ読めない形を含む #{unread} 本と、途中で対象外になった #{cut} 本を含む）は全部同じ"
