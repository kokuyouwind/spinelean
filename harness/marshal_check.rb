# frozen_string_literal: true

# Marshal.dump・Marshal.load の差分テスト（docs/decisions/2026-12-19-marshal.md）。
#
# ランダムな値（nil・true・false・Integer・Float・String・Symbol・Array・Hash・Range の入れ子と、変数で共有した配列）を作り、
# CRuby・Spinel・意味論（CRuby モード / Spinel モード）で実行して stdout と終了ステータスを比べる。
#
# 1. バイトが決まる値（ASCII だけの String と、同じ値の Float・Bignum・Range を含まない）: `p Marshal.dump(v)` と、
#    読み戻した値が元と `==` か
# 2. ASCII だけの String と同じ値の Float を含む値: 読み戻した値の `p` と、元と `==` か（バイトは意味論が決めないので出さない）
#
# ASCII でない Symbol は Spinel がエンコーディングを書かない（下書き 2026-12-19-marshal-dump-symbol-utf8）ので入れない。
# ASCII でない String の `p` は CRuby の出力がロケールで変わるので、2. には入れない。
#
#   harness/marshal_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 60
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/marshal_check.rb [--seed N] [--count N]"
  end
end

# 値のソースを作る。exact なら、バイトが決まる値だけ（使った Float・Bignum・Range・String を覚えて重ねない）
class Gen
  def initialize(rng, exact)
    @rng = rng
    @exact = exact
    @used = {}
    @shared = []
  end

  attr_reader :shared

  def int
    case @rng.rand(6)
    when 0 then @rng.rand(-130..130)
    when 1 then @rng.rand(-70_000..70_000)
    when 2 then @rng.rand(-(2**31)..2**31)
    when 3 then @rng.rand(-(2**40)..2**40)
    when 4 then @rng.rand(-(2**63)..2**63)
    else (@rng.rand(2) == 0 ? 1 : -1) * @rng.rand(2**64..2**90)
    end
  end

  def float
    [0.5, 1.5, -2.25, 0.1, 100.0, 1e16, 1.5e-7, 123456.789, -0.0, 1e300, 3.0e-5, 0.001].sample(random: @rng) *
      [1, 1, 3, 7].sample(random: @rng)
  end

  # 同じ値を2回書かない（String はいつも、ほかは exact のときだけ。String は同じオブジェクトかで読み戻しが変わり、
  # Float・Bignum・Range はバイトが変わる）
  def fresh(src, always: false)
    return nil if (@exact || always) && @used[src]

    @used[src] = true
    src
  end

  def float_src = fresh(float.inspect)

  def leaf
    case @rng.rand(9)
    when 0 then %w[nil true false].sample(random: @rng)
    when 1, 2
      n = int
      n.abs >= 2**62 ? (fresh(n.to_s) || "0") : n.to_s
    when 3 then float_src || "nil"
    when 4 then ":#{%w[a b sym x_y E Range].sample(random: @rng)}"
    when 5
      strs = @exact ? ["é", "aé", "ñu", "日本", "z€z"] : ["", "a", "hello", "x y", "E", "Range"]
      fresh(strs.sample(random: @rng).inspect, always: true) || "1"
    when 6
      lo = @rng.rand(-5..5)
      fresh("(#{lo}#{%w[.. ...].sample(random: @rng)}#{lo + @rng.rand(0..9)})") || "3"
    when 7 then fresh("(#{@rng.rand(-3..3)}..)") || "4"
    else
      lo = float_src
      hi = float_src
      lo && hi && lo != hi ? fresh("(#{lo}..#{hi})") || "5" : "5"
    end
  end

  def value(depth)
    return leaf if depth.zero? || @rng.rand(3).zero?

    case @rng.rand(4)
    when 0, 1 then "[#{Array.new(@rng.rand(0..4)) { value(depth - 1) }.join(', ')}]"
    when 2
      keys = Array.new(@rng.rand(0..3)) { [@rng.rand(-9..9).to_s, ":k#{@rng.rand(5)}"].sample(random: @rng) }.uniq
      "{#{keys.map { "#{_1} => #{value(depth - 1)}" }.join(', ')}}"
    else
      @shared << "[#{Array.new(@rng.rand(1..3)) { value(depth - 1) }.join(', ')}]" if @shared.size < 3
      @shared.empty? ? "nil" : "s#{@rng.rand(@shared.size)}"
    end
  end
end

def program(rng, count, exact)
  src = +""
  count.times do |i|
    g = Gen.new(rng, exact)
    v = g.value(3)
    g.shared.each_with_index { |s, j| src << "s#{j} = #{s}\n" }
    src << "v#{i} = #{v}\n"
    src << (exact ? "p Marshal.dump(v#{i})\n" : "p Marshal.load(Marshal.dump(v#{i}))\n")
    src << "p Marshal.load(Marshal.dump(v#{i})) == v#{i}\n"
  end
  # 既定値つきの Hash
  src << "h = Hash.new(#{exact ? 7 : '"d"'})\nh[1] = 2\n"
  src << (exact ? "p Marshal.dump(h)\n" : "p Marshal.load(Marshal.dump(h))\n")
  src << "p Marshal.load(Marshal.dump(h))[5]\n"
  src
end

rng = Random.new(seed)
progs = [["marshal_exact.rb", program(rng, count, true)], ["marshal_roundtrip.rb", program(rng, count, false)]]

build = File.join(ROOT, "build", "marshal_check")
FileUtils.mkdir_p(build)
ok = true
progs.each do |name, prog|
  f = File.join(build, name)
  File.write(f, prog)
  c = run_cruby(f, timeout: 60)
  abort "marshal-check: CRuby の実行が失敗した（#{name}）: #{c.show[0, 300]}" unless c.status.zero?
  sp = run_spinel(f, build, timeout: 120)
  json = JSON.generate(SpinelAst.program(prog, f))
  lc = run_lean(json, "cruby", timeout: 300)
  ls = run_lean(json, "spinel", timeout: 300)
  [["意味論(cruby)", lc, "CRuby", c], ["Spinel", sp, "意味論(spinel)", ls], ["意味論(spinel)", ls, "CRuby", c]].each do |who, r, base_name, base|
    next if r.to_h == base.to_h

    ok = false
    diff = base.stdout.lines.zip(r.stdout.lines).each_with_index.find { |(x, y), _| x != y }
    puts "marshal-check: #{name} で #{who} が #{base_name} と違う: 行 #{diff&.last} #{diff&.first.inspect} #{r.show[0, 300]}"
  end
end

abort "marshal-check: 失敗" unless ok
puts "marshal-check: ok（ランダムな値 #{count * 2} 件の dump と読み戻し。CRuby・Spinel・意味論が一致）"
