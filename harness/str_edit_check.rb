# frozen_string_literal: true

# 文字の集合・置き換え・数の読み取りの String のメソッド（docs/decisions/2026-12-12-string-edits.md）のランダムな差分テスト。
#
# 短い ASCII の文字列で count・delete・squeeze・strip（集合の引数）・tr・tr_s・sub・gsub・scan・partition・rpartition・match?・
# byteindex・byterindex・byteslice・[i, len]・hex・oct・to_i(base)・sum・bytes・codepoints・lines を呼び、書き換えできる String
# （`+"..."`）で strip! から slice! までの書き換えるメソッドを呼ぶプログラムを作って、CRuby と意味論（CRuby モード）、
# Spinel と意味論（Spinel モード）を比べる。例外はクラスだけを出す（誤った範囲の ArgumentError のメッセージは Spinel と CRuby で違う）。
#
#   harness/str_edit_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 300
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/str_edit_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
ALPHA = ["a", "b", "c", "l", "o", "A", "Z", "0", "1", "9", "f", "x", "_", "-", "^", " ", "\n", "\r", "\t"].freeze
pick = ->(a) { a.sample(random: rng) }
pick_str = lambda do |max = 7|
  case rng.rand(6)
  when 0 then ["", "hello", "hello world", "a\nb\n", "aabbcc", " x\r\n", "a-b^c"].sample(random: rng)
  else Array.new(rng.rand(0..max)) { pick.(ALPHA) }.join
  end
end
pick_int = -> { rng.rand(-7..8) }
# 数として読む文字列（空白・符号・接頭辞・`_`・数字と文字）
NUM = ["0", "1", "7", "8", "9", "a", "f", "z", "F", "_", "x", "b", "o", "d", "X", "B"].freeze
pick_num = lambda do
  pre = ["", "", " ", "\t", "-", "+", " -"].sample(random: rng)
  pre + ["", "0", "0x", "0b", "0o", "0d", "0_"].sample(random: rng) + Array.new(rng.rand(0..5)) { pick.(NUM) }.join
end
# 文字の集合の指定（範囲・`^`・`-` を混ぜる。`c-a` のような誤った範囲も作る）
SET = ["a", "b", "c", "l", "o", "x", "A", "0", "9", " ", "\n", "-", "^", "_"].freeze
pick_set = lambda do
  case rng.rand(5)
  when 0 then "#{pick.(%w[a b c l x 0 A])}-#{pick.(%w[a c l o z 9 Z])}"
  when 1 then "^" + Array.new(rng.rand(1..3)) { pick.(SET) }.join
  else Array.new(rng.rand(0..3)) { pick.(SET) }.join
  end
end
# tr の src: Spinel は src に同じ文字が2度あると最初の位置を使う（CRuby は最後。reports/2026-12-12-str-tr-dup-src.md）ので、
# 補集合でない src では文字を重ねない
pick_src = lambda do
  case rng.rand(4)
  when 0 then "^" + Array.new(rng.rand(1..3)) { pick.(SET) }.join
  when 1 then "#{pick.(%w[a b l x 0])}-#{pick.(%w[a c o z 9])}"
  else %w[a b c l o x A 0 _ -].sample(rng.rand(1..3), random: rng).join
  end
end
pick_repl = -> { ["", "x", "xy", "XYZ", "-", "a-c", "0-9", "^"].sample(random: rng) }
# 文字列で探す引数（`\` と正規表現の特別な文字は使わない）
pick_pat = -> { ["", "l", "o", "lo", "a", "ab", "\n", "x", " ", "-"].sample(random: rng) }
pick_rep = -> { ["", "L", "<>", "-", "aa"].sample(random: rng) }

SET_METHODS = %w[count delete squeeze strip lstrip rstrip].freeze
BANGS0 = %w[strip! lstrip! rstrip! chomp! chop! capitalize! swapcase! squeeze! reverse! succ! next!].freeze

# Spinel は空の String の delete・tr・tr_s・delete!・tr!・tr_s! でも引数を読み、誤った範囲を ArgumentError にする（CRuby は読まずに
# `""`・nil を返す。reports/2026-12-12-str-tr-dup-src.md）ので、そのレシーバは空にしない
pick_recv = -> { (r = pick_str.call).empty? ? "a" : r }

plain_case = lambda do
  s = pick_recv.call.inspect
  case rng.rand(12)
  when 0, 1
    f = pick.(SET_METHODS)
    "#{s}.#{f}(#{Array.new(rng.rand(1..2)) { pick_set.call.inspect }.join(', ')})"
  when 2 then "#{s}.#{pick.(%w[tr tr_s])}(#{pick_src.call.inspect}, #{pick_repl.call.inspect})"
  when 3 then "#{s}.#{pick.(%w[sub gsub])}(#{pick_pat.call.inspect}, #{pick_rep.call.inspect})"
  when 4 then "#{s}.#{pick.(%w[scan partition rpartition match?])}(#{pick_pat.call.inspect})"
  when 5
    f = pick.(%w[byteindex byterindex])
    rng.rand(2).zero? ? "#{s}.#{f}(#{pick_pat.call.inspect})" : "#{s}.#{f}(#{pick_pat.call.inspect}, #{pick_int.call})"
  when 6
    i = pick_int.call
    case rng.rand(4)
    when 0 then "#{s}.byteslice(#{i})"
    when 1 then "#{s}.byteslice(#{i}, #{pick_int.call})"
    when 2 then "#{s}[#{i}, #{pick_int.call}]"
    else "#{s}.slice(#{i}, #{pick_int.call})"
    end
  when 7, 8
    n = pick_num.call.inspect
    case rng.rand(4)
    when 0 then "#{n}.hex"
    when 1 then "#{n}.oct"
    else "#{n}.to_i(#{[0, 2, 8, 10, 16, 36, 3, 1, 37].sample(random: rng)})"
    end
  when 9 then rng.rand(2).zero? ? "#{s}.sum" : "#{s}.sum(#{[0, 1, 3, 8, 16, -2, 64].sample(random: rng)})"
  else "#{s}.#{pick.(%w[bytes codepoints lines])}"
  end
end

bang_case = lambda do
  s = pick_recv.call.inspect
  call =
    case rng.rand(7)
    when 0, 1 then pick.(BANGS0)
    when 2 then "#{pick.(%w[squeeze! delete! strip!])}(#{pick_set.call.inspect})"
    when 3 then "#{pick.(%w[tr! tr_s!])}(#{pick_src.call.inspect}, #{pick_repl.call.inspect})"
    when 4 then "#{pick.(%w[sub! gsub!])}(#{pick_pat.call.inspect}, #{pick_rep.call.inspect})"
    when 5 then "#{pick.(%w[delete_prefix! delete_suffix! chomp!])}(#{pick_pat.call.inspect})"
    else rng.rand(2).zero? ? "slice!(#{pick_pat.call.inspect})" : "slice!(#{pick_int.call})"
    end
  # Spinel の tr!・tr_s! は中身が変わらなければ nil を返す（CRuby は集合に入る文字があれば自分。reports/2026-12-12-str-tr-dup-src.md）ので、
  # その値は出さない
  call.start_with?("tr") ? "s = +#{s}\n  s.#{call}\n  p(s)" : "s = +#{s}\n  r = s.#{call}\n  p(r)\n  p(s)"
end

cases = Array.new(count) { rng.rand(4).zero? ? bang_case.call : "p(#{plain_case.call})" }

line = ->(body) { "begin\n  #{body}\nrescue ArgumentError\n  puts \"ArgumentError\"\nend\n" }

build = File.join(ROOT, "build", "str_edit_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "str-edit-check: #{label} が違う:\n  期待: #{expected.show[0, 400]}\n  実際: #{actual.show[0, 400]}"
end

prog = cases.map(&line).join
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "str-edit-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300))

abort "str-edit-check: 失敗" unless ok
puts "str-edit-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)、Spinel と意味論(spinel) が一致）"
