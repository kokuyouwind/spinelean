# frozen_string_literal: true

# 正規化と書記素のランダムな差分テスト（docs/decisions/2026-12-22-unicode-normalize.md）。
#
# 結合文字・合成の材料・ハングル・絵文字・インドの文字を混ぜた文字列で unicode_normalize・unicode_normalize!・unicode_normalized?・
# grapheme_clusters・each_grapheme_cluster を呼ぶプログラムを作って、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を
# 比べる。表にある文字の全部は tests/utf8_probes/norm_all.txt（utf8-check）と harness/unicode_norm_tables.rb が見る。
#
#   harness/unicode_norm_check.rb [--seed N] [--count N]

ENV["LC_ALL"] = "C.UTF-8"
require_relative "runners"

seed = 1
count = 250
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/unicode_norm_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
POOLS = [
  [0x61, 0x65, 0x55, 0x20, 0x0D, 0x0A], (0x300..0x34E).to_a, [0xE9, 0x1D9, 0x1E9B, 0x212B, 0x1F82, 0x958, 0x2ADC],
  [0xFB01, 0x2460, 0xFF76, 0xFF9E, 0x33FF, 0xFDFA, 0x3300], (0x1100..0x1113).to_a, (0x1160..0x1176).to_a, (0x11A7..0x11C3).to_a,
  [0xAC00, 0xAC01, 0xD788, 0xD7A3], [0xF71, 0xF72, 0xF73, 0xF74, 0xF75, 0xF80, 0xF81], [0x5B0, 0x5B4, 0x64B, 0x651, 0x9C7, 0x9BE],
  [0x915, 0x937, 0x94D, 0x93F, 0x93C, 0x200C, 0x200D], [0x1F468, 0x1F469, 0x200D, 0x1F3FD, 0xFE0F, 0x2764], (0x1F1E6..0x1F1EA).to_a,
  [0x600, 0xE33, 0xAD, 0x3042, 0x3099, 0x65E5], [*0x80..0xD7FF, *0xE000..0x1FFFF]
].freeze
lit = lambda do
  few = Array.new(rng.rand(1..3)) { POOLS.sample(random: rng) }
  "\"#{Array.new(rng.rand(1..8)) { format('\u{%X}', few.sample(random: rng).sample(random: rng)) }.join}\""
end
FORMS = ["", "(:nfc)", "(:nfd)", "(:nfkc)", "(:nfkd)"].freeze
prog = +""
count.times do
  s = lit.call
  f = FORMS.sample(random: rng)
  prog << case rng.rand(5)
          when 0, 1 then "p #{s}.unicode_normalize#{f}.codepoints\n"
          when 2 then "p [#{s}.unicode_normalized?#{f}, #{s}.unicode_normalize#{f}.unicode_normalized?#{f}]\n"
          when 3 then "x = +#{s}\nx.unicode_normalize!#{f}\np x.codepoints\n"
          else ["p #{s}.grapheme_clusters.map { |g| g.codepoints }\n",
                "#{s}.each_grapheme_cluster { |g| p g.codepoints }\n"].sample(random: rng)
          end
end

build = File.join(ROOT, "build", "unicode_norm_check")
FileUtils.mkdir_p(build)
path = File.join(build, "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  i = expected.stdout.lines.zip(actual.stdout.lines).index { |a, b| a != b }
  puts "unicode-norm-check: #{label} が違う（出力の #{i.to_i + 1} 行目から）:\n  期待: #{expected.stdout.lines[i.to_i]}" \
       "  実際: #{actual.stdout.lines[i.to_i]}  #{actual.exc}"
end
c = run_cruby(path, timeout: 60)
abort "unicode-norm-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300))
abort "unicode-norm-check: 失敗" unless ok
puts "unicode-norm-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)、Spinel と意味論(spinel) が一致）"
