# frozen_string_literal: true

# ランダムな引数を渡して起動したときの ARGV（docs/decisions/2026-12-23-argv-args.md）の差分テスト。
#
# 引数の列（空文字列、空白・改行入り、`-` で始まるもの、日本語、数字に見えるもの）を作り、下の3つのプログラムを、CRuby・Spinel・
# 意味論（引数は SpinelAst.with_input で渡す）で動かして比べる。
#   any  どんな文字列でもよいもの: 並び・長さ・中身と、shift で読み進めるオプションの処理
#   nums 数字に見える文字列の to_i と合計。Spinel モードで RangeError になる大きさと、意味論が対象外にする `0d` の形は入れない
#   frozen  引数の凍結: frozen?・書き換えたときの FrozenError とメッセージ・dup と +s・encoding（docs/decisions/2026-12-23-argv-frozen.md）
#
#   harness/argv_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 60
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/argv_check.rb [--seed N] [--count N]"
  end
end

ANY = <<~'RUBY'
  def options(xs)
    opts = {}
    rest = []
    until xs.empty?
      x = xs.shift
      if x == "--"
        rest += xs
        break
      elsif x.start_with?("-") && x.size > 1
        opts[x] = xs.first
      else
        rest << x
      end
    end
    p opts, rest
  end

  p ARGV, ARGV.size, ARGV.first, $*.last
  ARGV.each { |a| p a.size, a.bytesize, a.empty?, a.reverse, a == "-x" }
  puts ARGV
  puts ARGV.join("|")
  p ARGV.sort, ARGV.uniq.size, ARGV.index("a b")
  options(ARGV)
  p ::ARGV
  ARGV << "z"
  p Object::ARGV
RUBY

NUMS = <<~'RUBY'
  def total(xs)
    xs.sum { |x| x.to_i }
  end

  ARGV.each { |a| p a.to_i }
  puts total(ARGV)
  puts ARGV.empty? ? "none" : ARGV.map { |a| a.to_i }.max
RUBY

FROZEN = <<~'RUBY'
  def try(s, n)
    case n % 4
    when 0 then s << "z"
    when 1 then s.replace("b")
    when 2 then s.concat("a", "b")
    else s.insert(0, "x")
    end
    "changed"
  rescue FrozenError => e
    e.message
  end

  p ARGV.frozen?, ARGV.map { |a| a.frozen? }, ARGV.map { |a| a.encoding }
  ARGV.each_with_index do |a, i|
    b = a.dup
    puts try(a, i), try(b, i), try(+a, i)
    p a, b, b.frozen?, a == b, a.size, a.reverse, a + "!"
  end
  ARGV << "last".dup
  puts ARGV.uniq.sort.inspect, ARGV.join("|") # 中身が同じ別々の String の sort は意味論の対象外
RUBY

rng = Random.new(seed)
WORDS = ["", " ", "a b", "a\nb", "\t", "-x", "-", "--", "--help", "--name=あ", "-5", "日本語", "é", "😀", "\"", "'", "\\", "\#{1}", "$x", "*", "0", "nil",
         "\u0001", "ａ"].freeze
CHARS = ["a", "Z", "0", "9", "-", "_", " ", "\n", "あ", "ß", "\"", "\\", "#", "{", "$", "."].freeze
NUMBERS = ["", "0", "-0", "+7", "1_000", "1__0", "_1", "0x1f", "0b11", "017", " 42", "\n8", "3.9", "1e3", "- 5", "--5", "12abc", "あ1", "１"].freeze
any = -> { rng.rand(2).zero? ? WORDS.sample(random: rng) : Array.new(rng.rand(1..6)) { CHARS.sample(random: rng) }.join }
num = -> { rng.rand(2).zero? ? NUMBERS.sample(random: rng) : rng.rand(-10**rng.rand(1..15)..10**15).to_s }

build = File.join(ROOT, "build", "argv_check")
FileUtils.mkdir_p(build)
bad = 0
runs = 0
{ "any" => [ANY, any], "nums" => [NUMS, num], "frozen" => [FROZEN, any] }.each do |name, (src, gen)|
  path = File.join(build, "#{name}.rb")
  File.write(path, src)
  prog = SpinelAst.program(src, path)
  lists = [[], *Array.new(count / 3 - 1) { Array.new(rng.rand(1..5)) { gen.call } }].uniq
  lists.each do |list|
    input = ProgramInput.new(args: list)
    json = JSON.generate(SpinelAst.with_input(prog, input))
    cruby = run_cruby(path, input:, timeout: 60)
    spinel = run_spinel(path, build, input:, timeout: 60)
    abort "argv-check: CRuby の実行が失敗した（#{name} #{list.inspect}）: #{cruby.show[0, 300]}" unless cruby.status.zero?
    runs += 1
    [["意味論(cruby) と CRuby", cruby, run_lean(json, "cruby", timeout: 60)],
     ["意味論(spinel) と Spinel", spinel, run_lean(json, "spinel", timeout: 60)]].each do |label, expected, actual|
      next if actual.to_h == expected.to_h

      bad += 1
      puts "argv-check: #{name} #{list.inspect}: #{label} が違う:\n  期待: #{expected.show[0, 600]}\n  実際: #{actual.show[0, 600]}"
    end
  end
end
puts "argv-check: #{bad.zero? ? 'ok' : "#{bad} 件の不一致"}（#{runs} 通りの引数, seed #{seed}）"
exit(bad.zero? ? 0 : 1)
