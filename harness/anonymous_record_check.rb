# frozen_string_literal: true

# 名前のない Struct・Data と、文面から計算するメンバーの並び（docs/decisions/2026-12-25-anonymous-records.md）のランダムな差分テスト。
#
#   $CRUBY harness/anonymous_record_check.rb [--seed N] [--count N]
#
# 作ったクラスを、変数・配列・メソッドの戻り値・ブロック・定数に流し、値・クラス・名前・表示・比較を見せる。

require_relative "random_compare"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/anonymous_record_check.rb [--seed N] [--count N]"
  end
end

class AnonymousRecordProgram
  TRY = "def try\n  p yield\nrescue ArgumentError, NoMethodError, TypeError, IndexError, NameError => e\n  puts \"\#{e.class}: \#{e.message.lines.first}\"\nend"

  def initialize(rng) = @rng = rng

  def source = [*(TRY if @rng.rand(3).zero?), *Array.new(1 + @rng.rand(2)) { pick(%i[local local looped made passed boxed named members members inside]) }.uniq.map { send(_1) }].join("\n")

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def int = @rng.rand(4)
  def value = pick([int.to_s, "\"s\"", "nil", "[1, 2]", ":q", "1.5"])

  # 作る式と、名前のあるメンバー
  def maker
    ms = pick([%w[a], %w[a b], %w[a b], %w[b a c], %w[name], %w[a class_name]])
    list = ms.map { ":#{_1}" }.join(", ")
    return ["Data.define(#{list})", ms, :data] if @rng.rand(4).zero?
    return ["Struct.new(#{list}, keyword_init: true)", ms, :keyword] if @rng.rand(16).zero?

    body = pick([nil, nil, nil, nil, nil, "def to_s = \"<\#{#{ms[0]}}>\"", "def twice = [#{ms[0]}, #{ms[0]}]"])
    ["Struct.new(#{list})#{" { #{body} }" if body}", ms, :struct]
  end

  def new_args(ms, kind)
    return "(#{ms.map { "#{_1}: #{value}" }.join(", ")})" if kind == :keyword || (kind == :data && @rng.rand(2).zero?)

    n = kind == :data ? ms.size : @rng.rand(ms.size + 1)
    "(#{Array.new(n) { value }.join(", ")})"
  end

  # 値 x を見せる文
  def shows(x, ms, kind)
    m = pick(ms)
    pick(["p #{x}", "p #{x}.#{m}", "puts #{x}.inspect", "puts \"v: \#{#{x}}\"", "p [#{x}, 1]", "p #{x}.to_h", "p({ k: #{x} })", "puts #{x}", "p #{x}.class.name", "p #{x}.frozen?",
          *(kind == :data ? ["p #{x}.with(#{m}: 9)"] : ["#{x}.#{m} = #{int}\np #{x}.#{m}", "p #{x}.to_a", "p #{x}[0]", "p #{x}.size"]), "p #{x}.members", "p #{x} == #{x}.dup"])
  end

  # クラスの値 k を見せる文
  def class_shows(k, ms, kind)
    pick(["p #{k}.name", "p #{k}.members", "p #{k}.name.inspect", "p #{k} == #{k}", "p #{k}.new#{new_args(ms, kind)} == #{k}.new#{new_args(ms, kind)}", "p #{k}.new#{new_args(ms, kind)}.class == #{k}",
          "puts #{k}", "p #{k}", "puts \"\#{#{k}}\"", "p [#{k}].size"])
  end

  def local
    make, ms, kind = maker
    k = "k#{@rng.rand(100)}"
    again = @rng.rand(5).zero? ? "\n#{k} = #{maker[0]}" : ""
    ["#{k} = #{make}", "x = #{k}.new#{new_args(ms, kind)}", *Array.new(3) { shows("x", ms, kind) }, *Array.new(1 + @rng.rand(2)) { class_shows(k, ms, kind) }].join("\n") + again + "\n#{shows("x", ms, kind)}"
  end

  # 何度も通る場所
  def looped
    make, ms, kind = maker
    args = new_args(ms, kind)
    body = pick(["k = #{make}\n  x = k.new#{args}\n  #{shows("x", ms, kind)}", "x = #{make}.new#{args}\n  #{shows("x", ms, kind)}\n  all << x", "all << #{make}.new#{args}", "p #{make}.new#{args}.#{ms[0]}", "puts #{make}.new#{args}.#{ms[0]}.inspect", "k = #{make}\n  all << k\n  p k.name", "k = #{make}\n  pr = proc { k.new#{args} }\n  p pr.call.#{ms[0]}"])
    after = pick(["p all.size", "p all.uniq.size", "p all[0] == all[1]", "p all.map(&:class).uniq.size", "h = {}\nall.each { |y| h[y] = 1 }\np h.size", "p all.include?(all[0])", "case all[0]\nwhen all[1] then p :same\nelse p :other\nend", "p all.index(all[1])", ""])
    "all = []\n2.times do\n  #{body}\nend\n#{after}"
  end

  # メソッドの戻り値
  def made
    make, ms, kind = maker
    args = new_args(ms, kind)
    if @rng.rand(2).zero?
      "def mk = #{make}\np mk.new#{args}.#{ms[0]}\n#{pick(["p mk == mk", "p mk.new#{args} == mk.new#{args}", "p mk.new#{args}.#{ms[0]} == 1", "p mk.name", "p mk.new#{args}", ""])}"
    else
      "def mv(n) = n > 0 ? #{make}.new#{args} : nil\nv = mv(1)\n#{shows("v", ms, kind)}\n#{pick(["p mv(0)", "p mv(1) == v", "p [v] - [mv(1)]", "p v == 1", "p mv(1).equal?(v)", "p [mv(1), v].uniq.size"])}"
    end
  end

  # 引数・ブロック・配列に渡す
  def passed
    make, ms, kind = maker
    args = new_args(ms, kind)
    ["def mk2(k) = k.new#{args}", "def id(v) = v", "c = id(#{make})", "y = mk2(c)", shows("y", ms, kind), class_shows("c", ms, kind), "[c].each { |q| p q.new#{args}.#{ms[0]} }"].join("\n")
  end

  def boxed
    make, ms, kind = maker
    args = new_args(ms, kind).then { _1.include?(":") && kind != :struct ? _1 : _1 }
    ["b = [#{make}, 5][#{pick([0, 0, 0, 1])}]", "begin\n  z = b.new#{args}\n  #{shows("z", ms, kind)}\nrescue NoMethodError => e\n  puts e.message\nend", "puts \"b: \#{b == 5}\"", "x = 1\nputs x, [x, [2]], \"\#{x + 1}\""].join("\n")
  end

  # 定数に入って名前が付く形
  def named
    make, ms, kind = maker
    args = new_args(ms, kind)
    ["n = #{make}", "Kn = #{pick(["n", "n.itself", "[n][0]", "n.new#{args}", "(n; 3)", "5"])}", "p n.name", "p n.new#{args}", pick(["p Kn", "p Kn.class", ""])].join("\n")
  end

  # `class` の中と条件の中
  def inside
    make, ms, kind = maker
    args = new_args(ms, kind)
    pick(["class Hold\n  attr_reader :v\n  def initialize = @v = #{make}.new#{args}\nend\nw = Hold.new.v\n#{shows("w", ms, kind)}", "if ARGV.empty?\n  t = #{make}\nelse\n  t = Integer\nend\nu = t.new#{args}\n#{shows("u", ms, kind)}",
          "g = nil\n[1].each { g = #{make}.new#{args} }\n#{shows("g", ms, kind)}", "@s = #{make}\n#{class_shows("@s", ms, kind)}\nr = @s.new#{args}\n#{shows("r", ms, kind)}", "class Hold2\n  #{make}\n  def f = 1\nend\np Hold2.new.f"])
  end

  # 文面から計算するメンバーの並び
  def members
    names = %w[a b c d e].sample(1 + @rng.rand(3), random: @rng)
    syms = pick(["%i[#{names.join(" ")}]", "[#{names.map { ":#{_1}" }.join(", ")}]"])
    strs = "%w[#{names.join(" ")}]"
    hash = "{ #{names.map { "#{_1}: #{int}" }.join(", ")} }"
    freeze = pick(["", ".freeze"])
    lines, list = pick([["KEYS = #{syms}#{freeze}", "KEYS"], ["KEYS = #{syms}#{freeze}", "KEYS.#{pick(%w[sort reverse])}"], ["KEYS = #{strs}#{freeze}", "KEYS.map(&:to_sym)"], ["KEYS = #{hash}#{freeze}", "KEYS.keys"],
                        ["KEYS = { x: #{syms}, y: 1 }#{freeze}", "KEYS[:x]"], ["ks = #{syms}", "ks"], ["ks = #{strs}", "ks.map { |s| s.to_sym }"], ["KEYS = #{syms}", "#{strs}.map(&:intern)"], ["module Mm\n  KEYS = #{syms}#{freeze}\nend", "Mm::KEYS"]])
    k = lines[/KEYS|ks/]
    k = "Mm::KEYS" if lines.start_with?("module")
    between = pick(["", "", "", "p #{k}.size", "p #{k}", "#{k} << :z rescue p(:frozen)", "#{k}.each { |s| p s }", "#{k}.#{pick(%w[to_a to_h freeze])}.#{pick(%w[clear pop shift])} rescue p(:frozen)", "#{k}.each { |s| s }.clear rescue p(:frozen)", "p(#{k}).clear rescue p(:frozen)", "#{k}.#{pick(%w[to_a freeze])}.each { |s| s << \"q\" } rescue p(:frozen)", "def chg(q) = q.clear\nchg(#{k}) rescue p(:frozen)", "#{k}.clear rescue p(:frozen)", "puts \"\#{#{k}}\"", *("ks = [:other]" if k == "ks"), "#{k}[0] = :zz rescue p(:frozen)", "u8 = #{k}\nu8.#{k == "KEYS" && lines.include?("{") ? "clear" : "pop"} rescue p(:frozen)"])
    data = @rng.rand(4).zero?
    front = !data && @rng.rand(5).zero? ? "nil, " : ""
    extra = @rng.rand(5).zero? ? ", :z9" : ""
    ["#{lines}", between, "Rm = #{data ? "Data.define" : "Struct.new"}(#{front}*#{list}#{extra})", "p Rm.members", *("p Rm.new(1)" unless data), "p Rm.name", pick(["p #{k}", ""])].join("\n")
  end
end

rng = Random.new(seed)
RandomCompare.compare("anonymous-record-check", seed, Array.new(count) { AnonymousRecordProgram.new(rng).source })
