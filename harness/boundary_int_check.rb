# frozen_string_literal: true

# 64ビットの境界の Integer（2**63 - 1、2**63、-2**63 - 1 など）を、添字・個数・長さ・ずらす幅として渡す式の差分テスト
# （docs/decisions/2026-12-24-boundary-ints.md）。
#
# 1. harness/boundary_int_cases.txt の式を1つずつ CRuby・Spinel・意味論で動かし、行の先頭の印のとおりかを確かめる。
#    式は `準備 ;; p に渡す式` の形でもよい。印は --update がつけ直す:
#      =  CRuby・Spinel・意味論の3つが一致
#      s  CRuby と Spinel が一致し、意味論の CRuby モードも同じだが、Spinel モードは対象外で止まる（Spinel モードは比べていない）
#      c  CRuby と意味論が一致し、Spinel は違う（意味論の Spinel モードは Spinel と同じか、対象外）
#      b  CRuby と意味論が一致し、意味論の Spinel モードも Spinel と違う（Spinel のバグの候補）
#      o  意味論の対象外（CRuby が NoMemoryError になりうる大きさなど。CRuby では動かさない）
# 2. 受け手・メソッド・引数をランダムに組み合わせた式を、CRuby と意味論（CRuby モード）で比べる。対象外と読めないものは数えるだけ。
# 3. harness/boundary_int_templates.txt の式に境界の値を入れ、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
#    ふだんは種で選んだものだけ。--all で全部（10分以上かかる）
#
#   harness/boundary_int_check.rb [--seed N] [--count N] [--update] [--all]

require "etc"
require_relative "runners"
Encoding.default_external = Encoding::UTF_8

seed = 1
count = 400
update = false
all = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--update" then update = true
  when "--all" then all = true
  else abort "usage: harness/boundary_int_check.rb [--seed N] [--count N] [--update] [--all]"
  end
end

CASES = File.join(__dir__, "boundary_int_cases.txt")
BUILD = File.join(ROOT, "build", "boundary_int_check")
FileUtils.mkdir_p(BUILD)
# 大きな個数の入れ物を先に作るメソッドが、環境のメモリを使い切らないようにする
MEM = 5 * 1024**3

def program(code)
  *setup, last = code.split(" ;; ")
  "#{setup.map { "#{_1}\n" }.join}begin\n  p(#{last})\nrescue StandardError => e\n  puts e.class, e.message\nend\n"
end

def lean(json, mode) = run_process([LEAN_RUN, mode], stdin_data: json, timeout: 20, mem: MEM)

# 項目を並べて動かし、ブロックの値を元の順に返す
def in_parallel(items)
  jobs = [Etc.nprocessors, 4].min
  pipes = Array.new(jobs) do |j|
    r, w = IO.pipe
    pid = fork do
      r.close
      w.write(Marshal.dump(items.each_with_index.filter_map { |x, i| [i, yield(x, i)] if i % jobs == j }))
      w.close
      exit!(0)
    end
    w.close
    [pid, r]
  end
  pipes.flat_map { |pid, r| Marshal.load(r.read).tap { Process.wait(pid) } }.sort_by(&:first).map(&:last)
end

# CRuby（出力と、例外で終わらないこと）と意味論（CRuby モード）の比べた結果: [:same | :bad | :cut | :unread, 説明, json, CRuby の結果]
def compare(src, path)
  File.write(path, src)
  json = JSON.generate(SpinelAst.program(src, path), max_nesting: 0)
  got = lean(json, "cruby")
  # 燃料切れ（大きな回数のくり返し）は、CRuby でも終わらない
  return [:cut, got.show, json] if got.exc == "LeanOutOfFuel"

  want = run_process([CRUBY, "--disable-gems", path], timeout: 20, mem: MEM)
  return [:cut, got.show, json] if got.stopped? && got.agrees?(want)

  [want.to_h == got.to_h ? :same : :bad, "CRuby: #{want.show}\n意味論: #{got.show}", json, want]
rescue SpinelAst::Unsupported => e
  [:unread, e.message]
end

def mark(code, i)
  path = File.join(BUILD, "case#{i}.rb")
  kind, why, json, want = compare(program(code), path)
  return ["o", why] if kind == :cut
  return ["x", why] unless kind == :same

  native = run_spinel(path, BUILD, timeout: 60)
  return ["x", "Spinel が時間切れか、途中で止められました: #{native.show}"] if native.status.nil? || native.status == -2 || native.exc == "Timeout"

  model = lean(json, "spinel")
  near = model.exc == "LeanOutOfModel" || native.exc.to_s.start_with?("SpinelCompileError") || model.to_h == native.to_h
  same = native.to_h == want.to_h && near
  [same ? (model.exc == "LeanOutOfModel" ? "s" : "=") : near ? "c" : "b", "#{why}\nSpinel: #{native.show}\n意味論(spinel): #{model.show}"]
end

lines = File.readlines(CASES, chomp: true)
cases = lines.each_with_index.reject { |l, _| l.empty? || l.start_with?("#") }
marks = in_parallel(cases) { |(l, _), i| mark(l[2..], i) }
wrong = cases.zip(marks).select { |(l, _), (m, _)| m == "x" || (!update && m != l[0]) }
unless wrong.empty?
  wrong.each { |(l, _), (m, why)| puts "#{l}\n  今の印: #{m}\n#{why.gsub(/^/, "  ")}" }
  abort "boundary-int-check: #{wrong.size} 件の式が印のとおりになりません（x は CRuby と意味論が違うか、読めないもの）"
end
if update
  cases.zip(marks) { |(l, k), (m, _)| lines[k] = m + l[1..] }
  File.write(CASES, "#{lines.join("\n")}\n")
end

INTS = %w[2**63-1 2**63 2**63-2 2**62 2**64 -2**63 -2**63-1 -2**63+1 2**31 2**31-1 -2**31-1].freeze
SMALL = %w[0 1 2 -1 5].freeze
int = ->(rng) { rng.rand(3).zero? ? SMALL.sample(random: rng) : INTS.sample(random: rng) }
range = ->(rng) { "(#{int[rng]}#{%w[.. ...].sample(random: rng)}#{int[rng]})" }
# 受け手 => 引数の形（i 整数、r 範囲、s 文字列、b ブロック）ごとのメソッド
TARGETS = {
  "[3, 1, 2]" => { "i" => %w[[] at fetch dig first last take drop slice slice! delete_at rotate rotate! min max pop shift * insert fill combination permutation],
                   "ii" => %w[[] slice slice! fetch insert values_at []= fill], "r" => %w[[] slice slice! values_at], "ib" => %w[each_slice each_cons fetch cycle] },
  "(+\"abcde\")" => { "i" => %w[[] slice slice! byteslice getbyte ljust rjust center *], "ii" => %w[[] slice slice! byteslice setbyte],
                      "r" => %w[[] slice slice! byteslice], "is" => %w[ljust rjust center insert], "si" => %w[index rindex byteindex split]  },
  "(1..3)" => { "i" => %w[first last min max take drop step], "ib" => %w[each_slice each_cons] },
  "[3, 1, 2].each" => { "i" => %w[first take drop min max], "ib" => %w[each_slice each_cons with_index] },
  "5" => { "i" => %w[[] >> round floor ceil truncate digits to_s chr gcd lcm pow], "ii" => %w[[]] },
  # 基数（`Integer(x, b)` は下の expr が書き分ける）
  "\"0x1f\"" => { "i" => %w[to_i Integer] },
  "\"abc\".match(/b(c)/)" => { "i" => %w[[] begin end offset values_at], "ii" => %w[[]], "r" => %w[[]] },
  "Struct.new(:a, :b).new(1, 2)" => { "i" => %w[[] dig values_at], "ii" => %w[[]=] }
}.freeze

expr = lambda do |rng|
  recv, table = TARGETS.to_a.sample(random: rng)
  shape, names = table.to_a.sample(random: rng)
  m = names.sample(random: rng)
  as = shape.delete("b").chars.map { |c| { "i" => int, "r" => range, "s" => ->(_) { "\"b\"" } }.fetch(c)[rng] }
  call = if m == "Integer" then "Integer(x, #{as[0]})"
         elsif m == "[]" then "x[#{as.join(", ")}]"
         elsif m == "[]=" then "(x[#{as[0]}] = #{as[1]})"
         elsif m.match?(/\A\W+\z/) then "x #{m} (#{as[0]})"
         else "x.#{m}(#{as.join(", ")})"
         end
  call += " { 7 }" if shape.end_with?("b")
  # ブロックなしの `cycle` などが作る Enumerator は、値を取り出さずに inspect する
  "x = #{recv} ;; [#{call}, x]"
end
rng = Random.new(seed)
random = Array.new(count) { expr[rng] }.uniq
results = in_parallel(random) { |code, i| compare(program(code), File.join(BUILD, "random#{i}.rb")).first(2) }
if (k = results.index { |kind, _| kind == :bad })
  puts random[k], results[k][1]
  abort "boundary-int-check: ランダムな式で CRuby と意味論が違います（--seed #{seed}）"
end

VALUES = [2**31 - 1, 2**31, 2**31 + 1, 2**32 + 1, 2**62 - 1, 2**62, 2**62 + 1, 2**63 - 2, 2**63 - 1, 2**63, 2**63 + 1, 2**64 - 1, 2**64, 2**64 + 1]
         .flat_map { |v| [v, -v] }.push(-2**63 - 2, 1, -1, -400).freeze
# 式の番号の行の後に、式の値か例外のクラスを出す。変数の型がほかの式と混ざらないように、式ごとにメソッドにする
def swept(xs)
  xs.map do |i, code|
    *setup, last = code.split(" ;; ")
    "puts \"@#{i}\"\ndef f#{i}\n#{setup.join("\n")}\nbegin; p((#{last})); rescue => e; puts e.class; end\nend\nf#{i}\n"
  end.join
end

# 番号 => 出力。まとめて動かし、コンパイルを断られたり途中で終わったりしたら分ける。1つでも動かないものは入れない
def native_outputs(xs, mode, name)
  path = File.join(BUILD, "#{name}.rb")
  File.write(path, swept(xs))
  r = mode == "cruby" ? run_process([CRUBY, "--disable-gems", path], timeout: 20, mem: MEM) : run_spinel(path, BUILD, timeout: 60)
  return r.stdout.split(/^@(\d+)\n/).drop(1).each_slice(2).to_h { |i, out| [i.to_i, out] } if r.exc.nil? && r.status == 0
  return {} if xs.size == 1 && r.exc.to_s.start_with?("SpinelCompileError") && r.status != -2
  return { xs[0][0] => r.show } if xs.size == 1

  half = xs.size / 2
  native_outputs(xs[0...half], mode, "#{name}a").merge(native_outputs(xs[half..], mode, "#{name}b"))
end

sweep = File.readlines(File.join(__dir__, "boundary_int_templates.txt"), chomp: true).reject { _1.start_with?("#") }.flat_map do |l|
  VALUES.map { |v| [l[2..].gsub(/(?<![A-Za-z_])_(?![A-Za-z_])/, v.to_s), l[0] == "!" && !v.between?(-2**63, 2**63 - 1) || l[0] == "m" && v >= 2**31] }
end
sweep = sweep.sample(300, random: rng) unless all
# [[モード, 式, 実物, 意味論], …] と、比べた数
swept_results = in_parallel(sweep.each_slice(25).to_a) do |part, k|
  xs = part.each_with_index.to_a
  %w[cruby spinel].map do |mode|
    model = xs.filter_map do |(code, skip), i|
      next if skip && mode == "spinel"

      path = File.join(BUILD, "sweep#{k}.rb")
      got = lean(JSON.generate(SpinelAst.program(swept([[i, code]]), path), max_nesting: 0), mode)
      [i, code, got.exc || got.status != 0 ? got.show : got.stdout.sub(/\A@\d+\n/, "")] unless %w[LeanOutOfModel LeanOutOfFuel].include?(got.exc)
    rescue SpinelAst::Unsupported
      nil
    end
    real = model.empty? ? {} : native_outputs(model.map { |i, code, _| [i, code] }, mode, "sweep#{k}#{mode}")
    # まとめたプログラムでは、ほかの式が同じ変数に入れる値で Spinel の型の決まり方が変わるので、違う式は1つだけで動かし直す
    model.each { |i, code, out| real.merge!(native_outputs([[i, code]], mode, "sweep#{k}#{mode}alone")) if real.key?(i) && real[i] != out }
    [mode, real.size, model.filter_map { |i, code, out| [code, real[i], out] if real.key?(i) && real[i] != out }]
  end
end.flatten(1)
wrong = swept_results.flat_map { |mode, _, bad| bad.map { |code, real, out| "#{code}\n  #{mode}: #{real.inspect}\n  意味論(#{mode}): #{out.inspect}" } }
abort "#{wrong.join("\n")}\nboundary-int-check: 境界の値を入れた式で #{wrong.size} 件の違い（--seed #{seed}）" unless wrong.empty?
swept_count = %w[cruby spinel].to_h { |mode| [mode, swept_results.sum { |m, size, _| m == mode ? size : 0 }] }

n = results.map(&:first).tally
abort "boundary-int-check: 比べられたランダムな式がありません" unless n[:same]
t = marks.map(&:first).tally
puts "boundary-int-check: ok（決まった式 #{cases.size} 件: 3つとも一致 #{t["="] || 0}、意味論の Spinel モードだけ対象外 #{t["s"] || 0}、CRuby と意味論が一致 #{(t["c"] || 0) + (t["b"] || 0)}、対象外 #{t["o"] || 0}。" \
     "ランダムな式 #{random.size} 件: 一致 #{n[:same]}、対象外 #{n[:cut] || 0}、読めない #{n[:unread] || 0}。" \
     "境界の値を入れた式 #{sweep.size} 件: CRuby と一致 #{swept_count["cruby"]}、Spinel と一致 #{swept_count["spinel"]}）"
