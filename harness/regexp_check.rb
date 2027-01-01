# frozen_string_literal: true

# 正規表現（docs/decisions/2026-12-13-regexp.md）のランダムな差分テスト。
#
# 意味論が読む書き方（文字・`.`・文字クラス・`\d\w\s\h`・アンカー・組・名前つきの組・`|`・繰り返し）でランダムな正規表現を作り、
# `=~`・`$~`・`$1`・`match`・`match?`・`scan`・`gsub`・`sub`・`gsub!`・`split`・`index`・`start_with?`・`===` と、
# `s[re]`・`slice`・`rindex`・`partition`・`rpartition`・limit つきの `split`・`gsub`/`sub` のブロックと Hash
# （docs/decisions/2026-12-13-regexp-more.md）と、Regexp・MatchData のメソッドを呼ぶプログラムを作って、
# CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。
# 意味論が決めない形（繰り返しの1回が空に当たるもの）を作らないよう、繰り返す部分はいつも1文字以上に当たる形にする。それでもできた
# 対象外のものは、除いて数だけを示す。
# --cruby-only では CRuby と意味論だけを比べ、Spinel が CRuby と違う形（下書きは「Spinel バグ報告の下書き」の reports/）も足す。
#
#   harness/regexp_check.rb [--seed N] [--count N] [--cruby-only]

require_relative "runners"

seed = 1
count = 200
cruby_only = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--cruby-only" then cruby_only = true
  else abort "usage: harness/regexp_check.rb [--seed N] [--count N] [--cruby-only]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }

# 正規表現の木を文字列で作る。返すのは [中身, 1文字以上に当たるか, 組の数]
gen = Object.new
# 後読みの中身（長さが決まるもの。docs/decisions/2026-12-13-regexp-lookaround.md）
BEHIND = ["a", "b", "\\d", "[ab]", ".", "ab", "a|bc", "\\w\\s", "^a", "\\ba", "a{2}", "(?:a|b)c", "\\A", "$"].freeze
gen.instance_variable_set(:@x, false)
gen.define_singleton_method(:x=) { |v| @x = v }
gen.define_singleton_method(:atom) do |depth, groups|
  case rng.rand(depth.positive? ? 16 : 13)
  when 0, 1, 2 then [pick.(%w[a b c 1]), true]
  when 3 then [".", true]
  when 4 then [pick.(["[ab]", "[^a]", "[a-c]", "[^\\d]", "[b1-2]", "[\\w ]"]), true]
  when 5 then [pick.(["\\d", "\\w", "\\s", "\\D", "\\W", "\\S", "\\h"]), true]
  # x オプションでは空白は読み飛ばされるので、空白の文字は `\ ` と書く
  when 6 then [pick.(["\\.", "\\-", @x ? "\\ " : " "]), true]
  when 7, 8 then [pick.(["a", "b"]), true]
  # 先読み・後読み（空に当たるので繰り返さない）
  when 9
    next ["(?<=#{pick.(BEHIND)})", false] if depth.zero?
    inner, = alt(depth - 1, groups)
    ["(?#{pick.(%w[= !])}#{inner})", false]
  when 10 then ["(?#{pick.(%w[<= <!])}#{pick.(BEHIND)})", false]
  # 後方参照（すでに開いた組だけ。空に当たりうるので繰り返さない。後ろの数字と続けて読まれないよう (?:…) で包む）
  when 11, 12
    next [pick.(%w[a b]), true] if groups[0].zero?
    n = rng.rand(1..groups[0])
    [groups[1] ? "\\k<g#{n}>" : "(?:\\#{n})", false]
  # 中に書くオプション `(?imx-imx:…)`（docs/decisions/2026-12-14-regexp-inline-options.md）。x を付け外しするときは、
  # 中の空白の書き方をそれに合わせる
  when 15
    fl = pick.(%w[i -i m i-m -m im x -x ix i-x])
    saved = @x
    @x = true if fl.match?(/\A[^-]*x/)
    @x = false if fl.match?(/-.*x/)
    inner, nn = alt(depth - 1, groups)
    @x = saved
    ["(?#{fl}:#{inner})", nn]
  else
    cap = rng.rand(3).positive?
    groups[0] += 1 if cap
    # 名前つきの組の正規表現（groups[1]）では、組はどれも名前つき（g1, g2, …）
    open = cap && groups[1] ? "(?<g#{groups[0]}>" : "("
    inner, nn = alt(depth - 1, groups)
    [cap ? "#{open}#{inner})" : "(?:#{inner})", nn]
  end
end
gen.define_singleton_method(:seq) do |depth, groups|
  items = Array.new(rng.rand(1..3)) do
    if rng.rand(8).zero?
      [pick.(["^", "$", "\\b", "\\B", "\\A", "\\z", "\\Z"]), false]
    # `(?i)` などは囲む組の終わりまで（後ろの `|` の枝も）にかかる。空白の読み方を変えないよう x は付け外ししない
    elsif rng.rand(12).zero?
      [pick.(%w[(?i) (?-i) (?m) (?i-m) (?-m) (?mi)]), false]
    else
      a, nn = atom(depth, groups)
      # 空に当たりうるものは繰り返さない（意味論は空の繰り返しを決めない）
      q = nn ? pick.(["", "", "", "*", "+", "?", "{1,2}", "{2}", "{0,2}", "*?", "+?", "??", "{,2}", "{2}?"]) : ""
      [a + q, nn && ["", "+", "{1,2}", "{2}", "+?"].include?(q)]
    end
  end
  # x オプションでは、並べたものの間に空白を置く（繰り返しの記号の前には置かない）
  [items.map(&:first).join(@x ? pick.([" ", "", "  "]) : ""), items.any?(&:last)]
end
gen.define_singleton_method(:alt) do |depth, groups|
  bs = Array.new(rng.rand(3).zero? ? 2 : 1) { seq(depth, groups) }
  [bs.map(&:first).join("|"), bs.all?(&:last)]
end
make_re = lambda do
  groups = [0, rng.rand(4).zero?]
  opts = pick.(["", "", "", "i", "m", "mi", "x", "ix", "mix"])
  gen.x = opts.include?("x")
  src, = gen.alt(2, groups)
  src += pick.(["", " # c", " #"]) if gen.instance_variable_get(:@x)
  ["/#{src.gsub("/", "\\/")}/#{opts}", groups[0], groups[1] && groups[0].positive?]
end
ALPHA = ["a", "b", "c", "A", "1", "2", " ", "_", "\n", ".", "-"].freeze
pick_str = -> { Array.new(rng.rand(0..8)) { pick.(ALPHA) }.join }
REPLS = ["X", "\\0", "<\\1>", "\\\\", "[\\&]", "\\`|\\'", "\\2", "", "\\x", "(\\+)", "\\k"].freeze

cases = Array.new(count) do |i|
  re, ng, named = make_re.call
  raw = pick_str.call
  s = raw.inspect
  pos = rng.rand(-3..9)
  # Spinel は Regexp#match の pos が長さより後ろだと nil（CRuby は長さに丸める）。比べるのは --cruby-only のときだけ
  mpos = cruby_only ? pos : [pos, raw.size].min
  # Spinel は中身が (?:…) の Regexp の to_s で外側を外さない。比べるのは --cruby-only のときだけ
  to_s = cruby_only || !re.start_with?("/(?") ? "re.to_s" : "re.source"
  k = rng.rand(0..ng)
  # 名前つきの組の正規表現では、組を名前で指すこともある（ない名前は IndexError）
  key = named && rng.rand(2).zero? ? ":g#{rng.rand(1..ng + 1)}" : k.to_s
  repls = named ? REPLS + ["<\\k<g1>>", "\\k<g#{ng}>\\k<g1>"] : REPLS
  lim = rng.rand(-2..3)
  body =
    case rng.rand(15)
    when 0
      "  r = #{s} =~ #{re}\n  p r\n  p $~\n  p [$~ && $~.size, $1, $2, $&, $`, $']"
    when 1
      "  m = #{re}.match(#{s}, #{mpos})\n  p m\n" \
        "  p [m.pre_match, m.post_match, m.captures, m.to_a, m.begin(0), m.end(#{k}), m.offset(#{k}), m.size, m[-1], m.values_at(0, -1), m.string] if m"
    when 2 then "  p #{s}.scan(#{re})\n  p #{s}.split(#{re})"
    when 3 then "  p #{s}.gsub(#{re}, #{pick.(repls).inspect})\n  p #{s}.sub(#{re}, #{pick.(repls).inspect})"
    when 4 then "  x = +#{s}\n  p x.#{pick.(%w[gsub! sub!])}(#{re}, #{pick.(repls).inspect})\n  p x"
    when 5 then "  p #{s}.index(#{re}, #{pos})\n  p #{s}.match?(#{re}, #{pos})\n  p #{s}.start_with?(#{re})"
    when 6 then "  re = #{re}\n  p re\n  p [re.source, #{to_s}, re.options, re.casefold?]\n  p(re === #{s})"
    when 7 then "  p(#{s}.match(#{re}))\n  p(#{s} !~ #{re})"
    when 8
      # Spinel は s[re, n] の負の n で nil を返す（CRuby は m[n] と同じ）。比べるのは --cruby-only のときだけ
      sl = cruby_only ? rng.rand(-2..ng + 1) : rng.rand(0..ng + 1)
      "  p [#{s}[#{re}], #{s}.slice(#{re}, #{sl}), #{s}.rindex(#{re}), #{s}.rindex(#{re}, #{pos})]\n" \
        "  p((#{s}[#{re}, #{key}] rescue :err))"
    when 9 then "  p #{s}.partition(#{re})\n  p #{s}.rpartition(#{re})\n  p #{s}.split(#{re}, #{lim})"
    when 10
      "  p #{s}.gsub(#{re}) { |x| \"<\#{x}>\" }\n  p #{s}.sub(#{re}) { |x| x.upcase }\n" \
        "  p #{s}.gsub(#{re}, \"a\" => \"Z\", \"b\" => 1, \"1\" => :s)"
    when 11
      "  m = #{re}.match(#{s})\n  p m\n  p [m.names, m.named_captures, m.to_a, m[1, 2]] if m\n" \
        "  p((m.begin(#{key}) rescue :err)) if m\n  p [#{re}.names, #{re}.named_captures]"
    when 12
      # `$~` を読むスコープの sub・gsub・scan（docs/decisions/2026-12-13-regexp-lookaround.md）
      "  p #{s}.sub(#{re}, #{pick.(repls).inspect})\n  p [$~, $1]\n  p #{s}.gsub(#{re}, #{pick.(repls).inspect})\n  p [$~, $&]\n" \
        "  p #{s}.scan(#{re})\n  p $~\n" \
        "  x = +#{s}\n  p x.#{pick.(%w[gsub! sub!])}(#{re}, \"Z\")\n  p [x, $~ && $~.pre_match]"
    when 13
      # `$~` を読むスコープの index・rindex（docs/decisions/2026-12-14-regexp-inline-options.md）。Spinel は rindex で `$~` を
      # 書かず、pos つきの index が当たらないとき前の `$~` を残す（下書き T53）。比べるのは --cruby-only のときだけ
      "  p #{s}.index(#{re})\n  p [$~, $1]\n" +
        (cruby_only ? "  p #{s}.index(#{re}, #{pos})\n  p $~\n  p #{s}.rindex(#{re})\n  p [$~, $&]\n" \
                      "  p #{s}.rindex(#{re}, #{pos})\n  p [$~, $`]" : "")
    else "  p #{s}.split(#{pick.(["\",\"", "\"a\"", "\"\"", "\"ab\""])}, #{lim})\n  p #{s}.split(#{re}) { |x| p x }"
    end
  "def c#{i}\n#{body}\nend\nputs \"case #{i}\"\nc#{i}\n"
end

build = File.join(ROOT, "build", "regexp_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  # 最初に違う行を示す
  e = expected.stdout.lines
  a = actual.stdout.lines
  i = (0...[e.size, a.size].max).find { e[_1] != a[_1] }
  puts "regexp-check: #{label} が違う（#{i.inspect} 行目: 期待 #{e[i].inspect}、実際 #{a[i].inspect}）\n  期待: #{expected.show[-300..] || expected.show}\n  実際: #{actual.show[-300..] || actual.show}"
end

path = File.join(build, cruby_only ? "cruby_only.rb" : "all.rb")
# 意味論が読まない正規表現（空の並びに当たる後方参照の直後の `$` など、CRuby が書いてあるとおりに照合しないもの）の呼び出しは、除いてやり直す
cut = 0
json = loop do
  prog = cases.join
  File.write(path, prog)
  json = JSON.generate(SpinelAst.program(prog, path))
  stopped = run_lean(json, "cruby", timeout: 300)
  break json unless stopped.exc == "LeanOutOfModel"

  # 止まる前までの出力は、除く前に CRuby と比べる
  before = run_cruby(path, timeout: 60)
  abort "regexp-check: 止まる前の出力が CRuby と違う\n  CRuby: #{before.stdout[0, stopped.stdout.size][-300..]}\n  意味論: #{stopped.stdout[-300..]}" unless before.stdout.start_with?(stopped.stdout)

  at = stopped.stdout[/.*^case (\d+)$/m, 1]
  cases.reject! { _1.start_with?("def c#{at}\n") } or break json
  cut += 1
  abort "regexp-check: 意味論の対象外が多すぎる（#{cut} 個）" if cut * 10 > count
end
c = run_cruby(path, timeout: 60)
abort "regexp-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
compare.call("意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
compare.call("意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300)) unless cruby_only

abort "regexp-check: 失敗" unless ok
puts "regexp-check: ok（#{count - cut} 個の呼び出しで CRuby と意味論(cruby)#{cruby_only ? "" : "、Spinel と意味論(spinel)"} が一致。対象外 #{cut}）"
