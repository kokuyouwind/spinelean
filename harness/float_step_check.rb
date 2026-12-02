# frozen_string_literal: true

# 段階47（docs/decisions/2026-12-02-float-step.md）: Float の step の差分テスト。
#
# ランダムな始まり・終わり・幅（Integer と Float の組み合わせ、10進の小数、逆向き、NaN・無限大）で
# `b.step(e, s) { |x| ... }`・`(a..b).step(s)`・`(a...b).step(s)` を CRuby・Spinel・意味論（CRuby モード / Spinel モード）で実行して比べる。
# 回数を先に計算する CRuby の ruby_float_step_size の誤差の扱い（err）が効く値（0.1 刻みなど）を多めに入れる。
#
#   harness/float_step_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 120
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/float_step_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
UNITS = [0.1, 0.2, 0.25, 0.3, 0.5, 0.7, 1.1, 1.0 / 3, 0.15, 0.01 * 7, 2.5, 1, 2, 3].freeze

def lit(v)
  case v
  when Integer then v.to_s
  when :inf then "(1.0 / 0.0)"
  when :ninf then "(-1.0 / 0.0)"
  when :nan then "(0.0 / 0.0)"
  else v.inspect
  end
end

def num(rng)
  case rng.rand(4)
  when 0 then rng.rand(-6..6)
  when 1 then rng.rand(-60..60) / 10.0
  when 2 then rng.rand(-600..600) / 100.0
  else (rng.rand(-30..30) * 0.1)
  end
end

def as_f(v) = v.is_a?(Symbol) ? { inf: Float::INFINITY, ninf: -Float::INFINITY, nan: Float::NAN }[v] : v.to_f

cases = []
until cases.size >= count
  kind = rng.rand(10)
  b = num(rng)
  u = UNITS.sample(random: rng)
  u = -u if rng.rand(2).zero?
  e = rng.rand(5).zero? ? num(rng) : b + u * rng.rand(0..25) + [0, 0, 1e-9, -1e-9, 0.05].sample(random: rng)
  e = e.round(6) if e.is_a?(Float)
  e = [:inf, :ninf, :nan].sample(random: rng) if kind == 9 && rng.rand(2).zero?
  u = [:inf, :ninf, :nan].sample(random: rng) if kind == 9 && e.is_a?(Numeric)
  if kind < 3
    # Range の step（始まりと終わりは Integer、幅は Float）
    b = b.round
    e = e.is_a?(Numeric) ? e.round : rng.rand(-6..6)
    u = u.is_a?(Integer) ? u + 0.5 : u
  end
  bf, ef, uf = as_f(b), as_f(e), as_f(u)
  next if uf.zero?
  # 回数が多すぎるものは外す（無限大の終わりで有限の幅は止まらない）
  n = (ef - bf) / uf
  next if uf.finite? && (n.nan? ? false : n > 40 || n.infinite?)
  next unless [b, e, u].any? { |v| v.is_a?(Float) || v.is_a?(Symbol) }
  cases << [kind < 3 ? (rng.rand(2).zero? ? :incl : :excl) : :num, b, e, u]
end

lines = cases.each_with_index.map do |(k, b, e, u), i|
  recv =
    case k
    when :incl then "(#{lit(b)}..#{lit(e)}).step(#{lit(u)})"
    when :excl then "(#{lit(b)}...#{lit(e)}).step(#{lit(u)})"
    else rng.rand(4).zero? && u == 1 ? "#{lit(b)}.step(#{lit(e)})" : "#{lit(b)}.step(#{lit(e)}, #{lit(u)})"
    end
  "a = []\nr = #{recv} { |x| a << x }\nputs \"#{i}: \#{a.inspect} \#{r.inspect}\"\n"
end
# 幅が 0 の ArgumentError と、ブロックの break
lines << "begin\n  1.0.step(2.0, 0.0) { |x| p x }\nrescue ArgumentError => e\n  puts e.message\nend\n"
lines << "begin\n  1.step(2.5, -0.0) { |x| p x }\nrescue ArgumentError => e\n  puts e.message\nend\n"
lines << "p(0.5.step(9.0, 0.5) { |x| break x * 10 if x > 2.2 })\n"
prog = lines.join

build = File.join(ROOT, "build", "float_step_check")
FileUtils.mkdir_p(build)
path = File.join(build, "float_step.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "float-step-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
ok = true
[["Spinel", run_spinel(path, build, timeout: 300)],
 ["意味論(cruby)", run_lean(json, "cruby", timeout: 600)],
 ["意味論(spinel)", run_lean(json, "spinel", timeout: 600)]].each do |name, r|
  next if r.to_h == c.to_h
  ok = false
  cl = c.stdout.lines
  rl = r.stdout.to_s.lines
  idx = cl.each_index.find { |i| cl[i] != rl[i] }
  puts "float-step-check: #{name} が違う（#{idx ? "#{idx + 1} 行目: CRuby #{cl[idx]&.chomp} / #{rl[idx]&.chomp}" : r.show[0, 300]}）"
end
abort "float-step-check: 失敗（プログラムは #{path}）" unless ok
puts "float-step-check: ok（#{cases.size} 個の step と例外・break。CRuby・Spinel・意味論で一致）"
