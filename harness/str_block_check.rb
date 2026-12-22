# frozen_string_literal: true

# ブロックをとる String のメソッド（docs/decisions/2026-12-12-string-blocks.md）のランダムな差分テスト。
#
# 短い ASCII の文字列で each_byte・each_codepoint・each_line・ブロックつきの bytes・chars・codepoints・lines・split・scan・
# sub・gsub と lines(sep)、書き換えできる String のブロックつきの split・scan・sub・gsub・sub!・gsub!、`$1` を読むブロック、
# ブロックつきの fetch_values を呼ぶプログラムを作って、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
# ブロックは渡された値を出し、ときどき break で抜ける。--cruby-only では CRuby と意味論だけを比べ、Spinel が CRuby と違う形
# （ブロックの中で受け手を書き換える each_byte・bytes・each_codepoint・codepoints、空の String の each_line(nil)、
# 受け手を書き換えた呼び出しをそのまま引数にする形。reports/2026-12-12-str-each-byte-snapshot.md）も足す。
#
#   harness/str_block_check.rb [--seed N] [--count N] [--cruby-only]

require_relative "runners"

seed = 1
count = 300
cruby_only = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--cruby-only" then cruby_only = true
  else abort "usage: harness/str_block_check.rb [--seed N] [--count N] [--cruby-only]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }
ALPHA = ["a", "b", "c", "l", "o", " ", " ", ",", "\n", "\n", "\r", "x"].freeze
pick_str = lambda do
  case rng.rand(5)
  when 0 then ["", "hello", "a\nb\n", "a,b,,c", " x  y ", "lol\n\nlo", "\n"].sample(random: rng)
  else Array.new(rng.rand(0..8)) { pick.(ALPHA) }.join
  end
end
# Spinel は空の String の each_line(nil) で何も渡さない（--cruby-only でだけ作る）
pick_sep = lambda do
  seps = ["\n", "l", "lo", ",", "o", "ab", "\n\n"]
  seps << "nil" if cruby_only
  s = pick.(seps)
  s == "nil" ? "nil" : s.inspect
end
pick_pat = -> { pick.(["", "l", "o", "lo", "a", ",", "\n", " ", "x"]) }
# gsub・sub のブロックの値（式展開と同じく to_s にする）
pick_repl = -> { pick.(["m * 2", "m.upcase", "\"<\" + m + \">\"", ":s", "nil", "1", "m.size", "[m]", "1.5", "true", "\"\""]) }
brk = ->(var) { rng.rand(4).zero? ? "k += 1; break #{var}.inspect if k == #{rng.rand(1..3)}; " : "" }

plain_case = lambda do
  s = pick_str.call
  s = "a" if !cruby_only && s.empty? # 空の String は each_line(nil) で Spinel と違う
  lit = s.inspect
  case rng.rand(9)
  when 0, 1
    f = pick.(%w[each_byte bytes each_codepoint codepoints chars])
    "k = 0\np(#{lit}.#{f} { |v| #{brk.("v")}p v })"
  when 2, 3
    f = pick.(%w[each_line lines])
    argp = rng.rand(3).zero? ? "" : "(#{pick_sep.call})"
    "k = 0\np(#{lit}.#{f}#{argp} { |v| #{brk.("v")}p v })"
  when 4 then "p(#{lit}.lines(#{pick_sep.call}))"
  when 5
    argp = pick.(["", "(#{pick_pat.call.inspect})", "(\" \")", "(\",\")"])
    "k = 0\np(#{lit}.split#{argp} { |v| #{brk.("v")}p v })"
  when 6 then "k = 0\np(#{lit}.scan(#{pick_pat.call.inspect}) { |v| #{brk.("v")}p v })"
  else
    f = pick.(%w[sub gsub])
    "k = 0\np(#{lit}.#{f}(#{pick_pat.call.inspect}) { |m| #{brk.("m")}p m; #{pick_repl.call} })"
  end
end

# 書き換えできる String（`+"..."`）。each_line・lines・chars・each_char は呼んだときの中身を回し、each_byte などはいまの中身を読む。
# 受け手を書き換えるのは --cruby-only だけ（Spinel は each_byte などで足した文字を渡さない）
mut_case = lambda do
  s = pick_str.call.inspect
  f = pick.(%w[each_line lines chars each_char each_byte bytes each_codepoint codepoints])
  argp = %w[each_line lines].include?(f) && rng.rand(2).zero? ? "(#{pick_sep.call})" : ""
  body =
    if cruby_only
      pick.(["x << \"ab\\n\" if x.size < 9", "x.clear if v == #{pick.(%w["a" 97 "b\\n"])}", "x.replace(\"lo\\n\") if x.size > 3",
             "x.upcase!"])
    else
      ""
    end
  # Spinel は受け手を書き換えた呼び出しをそのまま引数にすると呼んだときの中身を出すので、代入してから出す
  "x = +#{s}\nk = 0\nr = x.#{f}#{argp} { |v| #{brk.("v")}p v; #{body} }\np r\np x"
end

# docs/decisions/2026-12-22-string-block-more.md: 書き換えできる String のブロックつきの split・scan・sub・gsub・sub!・gsub!、組のある
# 正規表現の scan（引数1つと2つ）、`$1`・`$~` を読むブロック、ブロックつきの fetch_values。
RES = ["/l/", "/(l)(.)/", "/(o)|(a)/", "/x*/", "/([a-c])/", "/,|\\n/"].freeze
more_case = lambda do
  s = pick_str.call.inspect
  recv = rng.rand(3).zero? ? s : "x"
  sub = pick.(recv == "x" ? %w[sub gsub sub! gsub! gsub!] : %w[sub gsub])
  # 長さの変わる書き換えは sub!・gsub!・scan で RuntimeError（string modified）。ほかの書き換えは意味論の対象外
  touch = ->(f) { recv == "x" && %w[sub! gsub! scan].include?(f) && rng.rand(4).zero? ? "x << \"ab\"; " : "" }
  call =
    case rng.rand(7)
    when 0, 1
      "#{recv}.#{sub}(#{[pick_pat.call.inspect, pick.(RES)].sample(random: rng)}) { |m| #{brk.("m")}p m; #{touch.(sub)}#{pick_repl.call} }"
    when 2
      # `$1` を読むブロック（パターンは正規表現だけ）
      "#{recv}.#{sub}(#{pick.(RES)}) { |m| p $1, $~[0]; #{pick.(["m", "$1", "$1.to_s.upcase + \".\"", "$~.begin(0)"])} }"
    when 3
      "#{recv}.scan(#{[pick_pat.call.inspect, pick.(RES)].sample(random: rng)}) { |v| #{brk.("v")}p v; #{touch.("scan")}}"
    when 4 then "#{recv}.scan(#{pick.(["/(l)(.)/", "/(.)(.)/", "/(o)|(a)/"])}) { |a, b| p a, b#{pick.(["", ", $~[0]"])} }"
    when 5
      argp = pick.(["", "(#{pick_pat.call.inspect})", "(\" \")", "(\",\")"])
      "#{recv}.split#{argp} { |v| #{brk.("v")}p v }"
    else
      xs, ks = pick.([["[1, 2, 3]", %w[0 2 -1 3 -4 7]], ["{ a: 1, \"b\" => 2 }", %w[:a "b" :c "d" 1]]])
      "#{xs}.fetch_values(#{Array.new(rng.rand(0..3)) { pick.(ks) }.join(", ")}) { |v| #{brk.("v")}p v; [v] }"
    end
  # 書き換えたあとの例外（string modified）も比べる
  "x = +#{s}\nk = 0\nbegin\n  r = #{call}\n  p r\nrescue RuntimeError => e\n  p e.message\nend\np x"
end

cases = Array.new(count) do
  case rng.rand(8)
  when 0, 1 then mut_case.call
  when 2, 3, 4 then more_case.call
  else plain_case.call
  end
end

build = File.join(ROOT, "build", "str_block_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  puts "str-block-check: #{label} が違う:\n  期待: #{expected.show[0, 400]}\n  実際: #{actual.show[0, 400]}"
end

# `$1`・`$~` を読む文はメソッドに分ける（同じスコープのほかの split などが読めなくなるので）
prog = cases.each_with_index.map do |c, i|
  c.include?("$") ? "def re_case#{i}\n#{c}\nend\nre_case#{i}\n" : "begin\n#{c}\nend\n"
end.join
path = File.join(build, cruby_only ? "cruby_only.rb" : "all.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))
c = run_cruby(path, timeout: 60)
abort "str-block-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300)) unless cruby_only

abort "str-block-check: 失敗" unless ok
puts "str-block-check: ok（#{count} 個の呼び出しで CRuby と意味論(cruby)#{cruby_only ? "" : "、Spinel と意味論(spinel)"} が一致）"
