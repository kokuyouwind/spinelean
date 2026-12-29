# frozen_string_literal: true

# Kernel の変換関数（Integer・Float・String・Array）と nil の to_a・to_h・nil? の差分テスト
# （docs/decisions/2026-12-14-kernel-conversions.md）。
#
# 1. ランダムな文字列と基数で `Integer(s)`・`Integer(s, base)` を呼ぶプログラムを作り、CRuby・Spinel・意味論
#    （CRuby モード / Spinel モード）で実行して stdout と終了ステータスを比べる。ArgumentError はメッセージを出さず
#    「invalid radix」かどうかだけを出す（Spinel はメッセージの中の文字列を inspect しない。Artifact の下書き T55）
# 2. 決めた値で Integer・Float・String・Array と nil.to_a・nil.to_h・nil? を呼ぶプログラムを同じ4つで比べる
# 3. ランダムな文字列で `Float(s)`・`s.to_f` を呼ぶプログラム（docs/decisions/2026-12-14-kernel-conversions-more.md）。
#    16進・60 文字を越える文字列・符号つきの16進の to_f は CRuby と Spinel が違う（CRuby の読み直しの写しの癖。Spinel の
#    `0x1.` は下書き T55）ので、それを含む文字列は CRuby と意味論(cruby) だけで比べる
# 4. `exception: false` と、to_i・to_f・to_a を定義したユーザーのオブジェクトを渡す変換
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

# Float の文字列。数らしい形（符号・数字・`_`・小数点・指数・空白）を濃くして、ときどき文字を混ぜる
def float_case(rng, hex_ok)
  digs = ->(n, set = "0123456789") { Array.new(n) { set[rng.rand(set.size)] }.join }
  us = ->(t) { rng.rand < 0.2 ? t.chars.map { |c| rng.rand < 0.15 ? c + "_" : c }.join : t }
  body =
    case rng.rand(hex_ok ? 6 : 5)
    when 0..2
      t = us.(digs.(rng.rand(0..20)))
      t += "." + us.(digs.(rng.rand(0..20))) if rng.rand < 0.7
      t += %w[e E].sample(random: rng) + ["", "+", "-"].sample(random: rng) + us.(digs.(rng.rand(0..3))) if rng.rand < 0.5
      t
    when 3 then "0" * rng.rand(0..2) + "." + "0" * rng.rand(0..330) + digs.(rng.rand(1..18))
    when 4 then digs.(rng.rand(1..18)) + "e" + ["", "-"].sample(random: rng) + rng.rand(280..330).to_s
    else
      # 16進は有効なビットが 53 以内（13 桁まで。越えると意味論の対象外）
      t = %w[0x 0X].sample(random: rng) + us.(digs.(rng.rand(0..6), "0123456789abcdefABCDEF"))
      t += "." + us.(digs.(rng.rand(0..6), "0123456789abcdef")) if rng.rand < 0.5
      t += %w[p P].sample(random: rng) + ["", "+", "-"].sample(random: rng) + digs.(rng.rand(0..3)) if rng.rand < 0.5
      t
    end
  sp = [" ", "\t", "\n", "\v", "\f", "\r"]
  s = (rng.rand < 0.2 ? sp.sample(random: rng) : "") + ["", "", "-", "+"].sample(random: rng) + body
  s += sp.sample(random: rng) * rng.rand(1..2) if rng.rand < 0.2
  s += ["x", "_", ".", "e", "1", " 1"].sample(random: rng) if rng.rand < 0.1
  s = s.chars.shuffle(random: rng).join if rng.rand < 0.05
  s
end

# Spinel と CRuby が同じ結果になる文字列（16進を含まず、60 文字以下）
spinel_safe = ->(s) { !s.match?(/x/i) && s.size <= 60 }
fcases = Array.new(count) { float_case(rng, true) }
fprog = ->(ss) do
  t = +<<~RUBY
    def t(s)
      p(Float(s))
    rescue ArgumentError => e
      puts(e.message.start_with?("invalid value for Float()") ? "bad" : e.message)
    end
  RUBY
  ss.each { |x| t << "t(#{x.inspect})\np(#{x.inspect}.to_f)\n" }
  t
end
prog3 = fprog.(fcases.select(&spinel_safe))
prog4 = fprog.(fcases.reject(&spinel_safe) + ["0x1.", "0x1.8p1", "1" * 70 + " ", "1_" + "0" * 70, "-0x1_0", " -0x1.8p1"])

# ユーザーのクラスに定義できる変換のメソッドは to_i・to_f・to_a（to_int・to_str・to_ary を定義したクラスは
# harness/implicit_name_check.rb と implicit_table_check.rb が確かめる）
prog5 = <<~RUBY
  class A; end
  class D; def to_i; "s"; end; end
  class E; def to_i; raise "boom"; end; end
  class I; def to_a; [3]; end; end
  class J; def to_f; 2; end; end
  class K; def to_f; 2.5; end; def to_i; 9; end; end
  class N
    def initialize(v); @v = v; end
    def to_i; puts "to_i"; @v; end
  end
  S = Struct.new(:a, :b)

  def t
    p(yield)
  rescue TypeError => e
    puts "TypeError: " + e.message
  rescue ArgumentError => e
    puts "ArgumentError: " + e.message
  rescue RuntimeError => e
    puts "RuntimeError: " + e.message
  end

  t { Integer(A.new) }
  t { Integer(D.new) }
  t { Integer(E.new) }
  t { Integer(K.new) }
  t { Integer(N.new(7)) }
  t { Integer(K.new, 16) }
  t { Float(A.new) }
  t { Float(J.new) }
  t { Float(K.new) }
  t { Array(I.new) }
  t { Array(S.new(1, 2)) }
  t { Array(A.new).size }
  t { Integer(A.new, exception: false) }
  t { Integer(D.new, exception: false) }
  t { Integer(E.new, exception: false) }
  t { Integer(K.new, exception: false) }
  t { Integer(K.new, 16, exception: false) }
  t { Float(A.new, exception: false) }
  t { Float(J.new, exception: false) }
  ["12", "x", " 0b11 ", "", "1__2"].each { |s| t { Integer(s, exception: false) } }
  ["1.5", "x", "1e", " 2_0.5 ", ""].each { |s| t { Float(s, exception: false) } }
  [nil, :a, [1], 1.5, 0.0 / 0, 1.0 / 0, true].each { |v| t { Integer(v, exception: false) } }
  [nil, :a, [1], 3, true].each { |v| t { Float(v, exception: false) } }
  t { Integer(nil, 2, exception: false) }
  t { Integer(12, 8, exception: false) }
RUBY

build = File.join(ROOT, "build", "kernel_conv_check")
FileUtils.mkdir_p(build)
ok = true
[["kernel_conv_integer.rb", prog1], ["kernel_conv_values.rb", prog2], ["kernel_conv_float.rb", prog3],
 ["kernel_conv_float_cruby.rb", prog4], ["kernel_conv_objects.rb", prog5]].each do |name, prog|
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
    # 16進・長い文字列の Float は CRuby と意味論(cruby) だけで比べる（上の 3.）
    next if name == "kernel_conv_float_cruby.rb" && who != "意味論(cruby)"
    next if r.to_h == base.to_h
    ok = false
    diff = base.stdout.lines.zip(r.stdout.lines).each_with_index.find { |(x, y), _| x != y }
    puts "kernel-conv-check: #{name} で #{who} が #{base_name} と違う: 行 #{diff&.last} #{diff&.first.inspect} #{r.show[0, 300]}"
  end
end

abort "kernel-conv-check: 失敗" unless ok
puts "kernel-conv-check: ok（Integer の文字列 #{cases.size} 件、Float の文字列 #{fcases.size} 件、Integer・Float・String・Array・nil の値と" \
     "ユーザーのオブジェクト。CRuby・Spinel・意味論が一致）"
