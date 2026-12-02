#!/usr/bin/env ruby
# frozen_string_literal: true

# format・String#%・print の差分テスト（段階49。docs/decisions/2026-12-03-format-print.md）。
#
# ランダムな指示子（フラグ・幅・精度・変換の文字）と値を並べた Ruby のプログラムを作り、CRuby・Spinel・意味論
# （CRuby モード / Spinel モード）で実行して stdout を比べる。意味論の書式（lean/SpinelSem/FormatOps.lean と
# Eval.lean の formatE）と print を、実機と突き合わせるためのもの。
#
#   ruby harness/format_check.rb                 # 既定: シード 1、1 本あたり 300 行 × 2 本
#   ruby harness/format_check.rb --seed 7 --lines 3000 --files 5
#
# 意味論の対象外にした形（%e・%g・%c、# フラグ、負の数を符号のフラグなしで %x・%o・%b に出すもの、%d に文字列を渡すもの、
# %f の無限大・NaN）は作らない。%f の値は丸めの境目に近いもの（x.xx5 の形とその前後）を多めに作る。例外（引数が足りない ArgumentError、nil を渡した TypeError）は tests/programs/format_errors_*.rb で見る。

require_relative "runners"

opts = { seed: 1, lines: 300, files: 2 }
ARGV.each_slice(2) do |k, v|
  case k
  when "--seed" then opts[:seed] = Integer(v)
  when "--lines" then opts[:lines] = Integer(v)
  when "--files" then opts[:files] = Integer(v)
  else abort "usage: format_check.rb [--seed N] [--lines N] [--files N]"
  end
end

BUILD = File.join(ROOT, "build", "format_check")
FileUtils.mkdir_p(BUILD)
rng = Random.new(opts[:seed])

def lit(x)
  s = x.to_s
  s.start_with?("-") ? "(#{s})" : s
end

def rand_int(rng)
  case rng.rand(5)
  when 0 then rng.rand(-20..20)
  when 1 then rng.rand(-100_000..100_000)
  when 2 then [0, 1, -1, 255, -255, 9223372036854775807, -9223372036854775807].sample(random: rng)
  when 3 then rng.rand(-(2**62)..(2**62))
  else rng.rand(0..4096)
  end
end

def rand_float(rng)
  x = case rng.rand(10)
      when 0 then rng.rand(-1000..1000) / 8.0
      when 1 then rng.rand(-10**6..10**6) / 1000.0
      when 2 then (rng.rand(-200..200) + 0.5) / [1, 10, 100, 1000].sample(random: rng)
      when 3 then [0.0, -0.0, 0.1, 0.2, 0.3, 1.005, 2.675, 1e15, 1e-7, 5e-324, 123456789.125].sample(random: rng)
      when 4 then 10.0**rng.rand(-12..22) * [1, -1, 3, 0.999999].sample(random: rng)
      when 5 then [rng.rand(2**64)].pack("Q>").unpack1("G")
      when 6 then rng.rand * 10**rng.rand(-3..9)
      when 7, 8
        # 丸めの境目に近い値（x.xx5 の形と、その前後。CRuby の dtoa の近道が「ちょうど半分」とみなす範囲を試す）
        v = (rng.rand(-10**6..10**6) * 10 + 5).to_f / 10**rng.rand(1..9)
        [v, v.next_float, v.prev_float].sample(random: rng)
      else -rng.rand * 1000
      end
  x.finite? ? x : 1.5
end

def rand_str(rng)
  ["", "a", "hi", "hello", "Ruby", "a b", "12345678", "%", "x-y_z"].sample(random: rng)
end

def flags(rng, allowed)
  Array.new(rng.rand(0..2)) { allowed.sample(random: rng) }.uniq.join
end

def width(rng) = rng.rand(3).zero? ? "" : rng.rand(0..12).to_s

def prec(rng, max) = rng.rand(2).zero? ? "" : ".#{rng.rand(0..max)}"

# 指示子1つと、それに渡す値の式
def directive(rng)
  case rng.rand(10)
  when 0, 1, 2
    n = rand_int(rng)
    n = rng.rand(2).zero? ? n : n.to_f.truncate.to_f + [0.0, 0.25, 0.75].sample(random: rng) if rng.rand(5).zero? && n.abs < 2**52
    ["%#{flags(rng, ["-", "0", "+", " "])}#{width(rng)}#{prec(rng, 8)}#{%w[d i u].sample(random: rng)}", lit(n)]
  when 3, 4
    n = rand_int(rng)
    f = flags(rng, ["-", "0", "+", " "])
    n = n.abs if n.negative? && !f.include?("+") && !f.include?(" ")
    ["%#{f}#{width(rng)}#{prec(rng, 8)}#{%w[x X o b].sample(random: rng)}", lit(n)]
  when 5, 6, 7
    x = rng.rand(6).zero? ? rand_int(rng) % 100_000 : rand_float(rng)
    ["%#{flags(rng, ["-", "0", "+", " "])}#{width(rng)}#{prec(rng, 20)}f", lit(x)]
  else
    v = case rng.rand(5)
        when 0 then rand_int(rng).to_s
        when 1 then lit(rand_float(rng))
        when 2 then %w[nil true false].sample(random: rng)
        else rand_str(rng).inspect
        end
    ["%#{flags(rng, %w[-])}#{width(rng)}#{prec(rng, 6)}s", v]
  end
end

def line(rng)
  ds = Array.new(rng.rand(1..3)) { directive(rng) }
  seps = Array.new(ds.size + 1) { ["", "|", " ", "x=", "%%", "--"].sample(random: rng) }
  fmt = seps.first + ds.each_with_index.map { |(d, _), i| d + seps[i + 1] }.join
  args = ds.map(&:last)
  case rng.rand(6)
  when 0 then "puts \"#{fmt}\" % [#{args.join(', ')}]"
  when 1
    args.size == 1 ? "puts \"#{fmt}\" % #{args[0]}" : "puts sprintf(\"#{fmt}\", #{args.join(', ')})"
  when 2 then "printf(\"#{fmt}\\n\", #{args.join(', ')})"
  when 3 then "print format(\"#{fmt}\", #{args.join(', ')}), \"\\n\""
  else "puts format(\"#{fmt}\", #{args.join(', ')})"
  end
end

failed = false
total = 0
opts[:files].times do |fi|
  src = File.join(BUILD, "format_#{opts[:seed]}_#{fi}.rb")
  File.write(src, Array.new(opts[:lines]) { line(rng) }.join("\n") + "\n")
  json = JSON.generate(SpinelAst.program(File.read(src), src))
  results = {
    "cruby" => run_cruby(src),
    "spinel" => run_spinel(src, BUILD),
    "lean(cruby)" => run_lean(json, "cruby"),
    "lean(spinel)" => run_lean(json, "spinel")
  }
  total += opts[:lines]
  base = results["cruby"]
  bad = results.reject { |_, r| r.to_h == base.to_h }
  if bad.empty?
    puts "format-check: PASS #{File.basename(src)} (#{opts[:lines]} lines)"
  else
    failed = true
    puts "format-check: FAIL #{File.basename(src)}"
    lines = File.readlines(src)
    bad.each do |who, r|
      puts "  #{who}: #{r.show[0, 200]}" if r.exc || r.status != base.status
      r.stdout.lines.zip(base.stdout.lines).each_with_index do |(got, want), i|
        next if got == want
        puts "  #{who} line #{i + 1}: #{lines[i]&.strip}  got=#{got.inspect} want=#{want.inspect}"
        break
      end
    end
  end
end
puts "format-check: #{failed ? 'FAILED' : 'ok'} (#{total} lines, seed #{opts[:seed]})"
exit(failed ? 1 : 0)
