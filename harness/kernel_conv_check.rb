# frozen_string_literal: true

# Kernel の変換関数（Integer・Float・String・Array）と nil の to_a・to_h・nil? の差分テスト
# （docs/decisions/2026-12-14-kernel-conversions.md）。
#
# 1. ランダムな文字列と基数で `Integer(s)`・`Integer(s, base)` を呼ぶプログラムを作り、CRuby・Spinel・意味論
#    （CRuby モード / Spinel モード）で実行して stdout と終了ステータスを比べる。ArgumentError はメッセージを出さず
#    「invalid radix」かどうかだけを出す（Spinel はメッセージの中の文字列を inspect しない。Artifact の下書き T55）
# 2. 決めた値で Integer・Float・String・Array と nil.to_a・nil.to_h・nil? を呼ぶプログラムを同じ4つで比べる
#
#   harness/kernel_conv_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 400
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/kernel_conv_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
# 数字・基数の接頭辞・`_`・空白・符号を濃くした文字（NUL は意味論の対象外なので入れない）
alphabet = %w[0 0 0 1 1 7 8 9 a f z Z x X b o O d _ _ + - .] + [" ", "\t", "\n"]
bases = [nil, nil, nil, 0, 2, 8, 10, 16, 36, -8, -1]
cases = Array.new(count) do
  s = Array.new(rng.rand(0..7)) { alphabet.sample(random: rng) }.join
  [s, bases.sample(random: rng)]
end
# 大きな数。Spinel モードは int64 に収まらなければ RangeError（意味論はそれを rescue する形を対象外にする）なので、
# 収まらないものは最後の1つだけにして、rescue せずにプログラムを終わらせる
cases += [["9223372036854775807", nil], ["-9223372036854775808", nil], ["-0x8000000000000000", nil],
          ["1_000_000", nil], ["zz", 36], ["0b1", 16], ["9_223_372_036_854_775_808", nil]]

prog1 = +<<~RUBY
  def t(s)
    p(Integer(s))
  rescue ArgumentError => e
    puts(e.message.start_with?("invalid radix") ? "radix" : "bad")
  end

  def tb(s, b)
    p(Integer(s, b))
  rescue ArgumentError => e
    puts(e.message.start_with?("invalid radix") ? "radix" : "bad")
  end
RUBY
cases.each { |s, b| prog1 << (b.nil? ? "t(#{s.inspect})\n" : "tb(#{s.inspect}, #{b})\n") }

prog2 = <<~RUBY
  def show(v)
    p v
  rescue TypeError => e
    puts "TypeError: " + e.message
  end

  def ti(v)
    p(Integer(v))
  rescue TypeError => e
    puts "TypeError: " + e.message
  rescue ArgumentError => e
    puts "ArgumentError: " + e.message
  rescue FloatDomainError => e
    puts "FloatDomainError: " + e.message
  end

  def tf(v)
    p(Float(v))
  rescue TypeError => e
    puts "TypeError: " + e.message
  end

  [1, -7, 2.5, -2.5, "12", " 0x1F ", "0o17", "1_000", nil, true, false, :sym, [1, 2], { a: 1 }, 1..3].each { |v| ti(v) }
  [0.0 / 0, 1.0 / 0, 1e3].each { |v| ti(v) }
  [1, -3, 2.5, nil, true, :sym, [1], { a: 1 }, 1..2].each { |v| tf(v) }
  ["12", "z"].each do |s|
    p(Integer(s, 36))
  end
  begin
    Integer(12, 8)
  rescue ArgumentError => e
    puts e.message
  end
  begin
    Integer("12", 1)
  rescue ArgumentError => e
    puts e.message
  end
  p(Integer(12, 0))
  [1, 2.5, "s", nil, true, :sym, [1, [2]], { a: 1 }, 1..3, 1...1].each { |v| p(String(v)) }
  s = +"ab"
  t = String(s)
  t << "c"
  p s
  [nil, [1], { a: 1, b: 2 }, 1..3, 1...1, 5, 2.5, "ab", :sym, true].each { |v| p(Array(v)) }
  a = [1]
  b = Array(a)
  b << 2
  p a
  p nil.to_a, nil.to_h
  x = nil.to_a
  x << 1
  p x, nil.to_a
  [nil, 0, false, "", [], :nil].each { |v| p v.nil? }
  p :abc.intern
RUBY

build = File.join(ROOT, "build", "kernel_conv_check")
FileUtils.mkdir_p(build)
ok = true
[["kernel_conv_integer.rb", prog1], ["kernel_conv_values.rb", prog2]].each do |name, prog|
  f = File.join(build, name)
  File.write(f, prog)
  c = run_cruby(f, timeout: 60)
  abort "kernel-conv-check: CRuby の実行が失敗した（#{name}）: #{c.show[0, 300]}" unless c.status.zero?
  sp = run_spinel(f, build, timeout: 120)
  json = JSON.generate(SpinelAst.program(prog, f))
  lc = run_lean(json, "cruby", timeout: 300)
  ls = run_lean(json, "spinel", timeout: 300)
  # Spinel は int64 に収まらない数を RangeError にするので、Spinel と意味論(spinel) を比べる
  [["意味論(cruby)", lc, "CRuby", c], ["Spinel", sp, "意味論(spinel)", ls], ["意味論(spinel)", ls, "CRuby", c]].each do |who, r, base_name, base|
    next if who == "意味論(spinel)" && base_name == "CRuby" && name == "kernel_conv_integer.rb"
    next if r.to_h == base.to_h
    ok = false
    diff = base.stdout.lines.zip(r.stdout.lines).each_with_index.find { |(x, y), _| x != y }
    puts "kernel-conv-check: #{name} で #{who} が #{base_name} と違う: 行 #{diff&.last} #{diff&.first.inspect} #{r.show[0, 300]}"
  end
end

abort "kernel-conv-check: 失敗" unless ok
puts "kernel-conv-check: ok（Integer の文字列 #{cases.size} 件と、Integer・Float・String・Array・nil の値。CRuby・Spinel・意味論が一致）"
