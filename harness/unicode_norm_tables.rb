# frozen_string_literal: true

# Unicode の正規化（NFC・NFD・NFKC・NFKD）と書記素の表を、固定した CRuby から作る
# （docs/decisions/2026-12-22-unicode-normalize.md。make check の unicode-norm-tables）。
#
# 意味論の lean/SpinelSem/UnicodeNormData.lean（生成物。手で編集しない）と、それを確かめる差分テストの式
# tests/utf8_probes/norm_all.txt を作る。正規化の表は CRuby の unicode_normalize/tables.rb から、書記素の分類は Onigmo の
# `\p{Grapheme_Cluster_Break=…}` と `\p{Extended_Pictographic}` から取る。
# 正規化の手順は Unicode の規則（UAX #15）に、CRuby の並べ替えの切り方（下の decompose）を合わせたもの。書記素は、
# CRuby は Onigmo の `\X`、意味論は隣どうしの規則（UAX #29）で分ける。下の Ruby の関数は UnicodeNormOps.lean と同じ手順で、
# 全部の文字と、乱数で作った文字列で CRuby と同じ結果になることを確かめてから書き出す。
#
#   ruby harness/unicode_norm_tables.rb           # 検査（生成物が CRuby から作り直したものと同じか）
#   ruby harness/unicode_norm_tables.rb --update  # 作り直す（CRuby の版を変えたとき）
# どちらも固定した CRuby で動かす（表を CRuby から読むため）。

ENV["LC_ALL"] = "C.UTF-8"
Encoding.default_external = Encoding::UTF_8
abort "unicode-norm-tables: 固定した CRuby（4.0.4）で動かす: いまは #{RUBY_VERSION}" unless RUBY_VERSION == "4.0.4"
"é".unicode_normalize # 表を読み込ませる

ROOT = File.expand_path("..", __dir__)
LEAN_OUT = File.join(ROOT, "lean", "SpinelSem", "UnicodeNormData.lean")
PROBE_OUT = File.join(ROOT, "tests", "utf8_probes", "norm_all.txt")
CPS = (0..0x10FFFF).reject { |c| (0xD800..0xDFFF).cover?(c) }.freeze

one = ->(h) { h.to_h { |k, v| [k.ord, v.codepoints] }.sort.to_h }
CANON = one.(UnicodeNormalize::DECOMPOSITION_TABLE)
COMPAT = one.(UnicodeNormalize::KOMPATIBLE_TABLE)
COMP = UnicodeNormalize::COMPOSITION_TABLE.to_h { |k, v| [k.codepoints, v.ord] }.sort.to_h
CCC = UnicodeNormalize::CLASS_TABLE.to_h { |k, v| [k.ord, v] }.reject { |_, v| v.zero? }.sort.to_h

# 書記素の分類。番号は UnicodeNormOps.lean の gcClass と同じ（0 はそのほか）。LV・LVT は番号の計算でわかるので表に入れない
GC_NAMES = { "Control" => 1, "CR" => 2, "LF" => 3, "Extend" => 4, "ZWJ" => 5, "SpacingMark" => 6, "Prepend" => 7,
             "Regional_Indicator" => 8, "L" => 9, "V" => 10, "T" => 11 }.freeze
GCLASS = {}
ALL = CPS.pack("U*").freeze
add_class = lambda do |re, n|
  ALL.scan(re) do |x|
    c = x.ord
    abort format("unicode-norm-tables: U+%X の書記素の分類が2つある", c) if GCLASS[c]
    GCLASS[c] = n
  end
end
GC_NAMES.each { |k, n| add_class.(Regexp.new("\\p{Grapheme_Cluster_Break=#{k}}"), n) }
add_class.(/\p{Extended_Pictographic}/, 12)
add_class.(/\p{InCB=Consonant}/, 16)
# インドの文字の連結子の規則（GB9c）で Extend を分ける: 連結子（InCB=Linker）と、連結を切る U+200C（ZWNJ）。残りの Extend と ZWJ が
# InCB=Extend と一致することを確かめる
ALL.scan(/\p{InCB=Linker}/) { |x| GCLASS[x.ord] == 4 ? GCLASS[x.ord] = 15 : abort("unicode-norm-tables: Extend でない連結子") }
GCLASS[0x200C] == 4 ? GCLASS[0x200C] = 17 : abort("unicode-norm-tables: U+200C が Extend でない")
unless GCLASS.select { |_, v| [4, 5].include?(v) }.keys.sort == ALL.scan(/\p{InCB=Extend}/).map(&:ord).sort
  abort "unicode-norm-tables: InCB=Extend が Extend・ZWJ から作れない"
end

# --- UnicodeNormOps.lean と同じ手順 ---

def decomp(c)
  s = c - 0xAC00
  return CANON[c] || [c] unless s >= 0 && s < 11_172
  t = s % 28
  [0x1100 + s / 588, 0x1161 + s % 588 / 28] + (t.zero? ? [] : [0x11A7 + t])
end

def reorder(ns)
  ns.reverse.reduce([]) do |acc, c|
    k = CCC.fetch(c, 0)
    i = acc.index { |d| !(CCC.fetch(d, 0).positive? && CCC.fetch(d, 0) < k) } || acc.size
    acc.dup.insert(i, c)
  end
end

# 分解する前の文字の結合クラスが 0 の文字ごとに切り、切った部分ごとに分解して並べ替える（CRuby の切り出し方。UnicodeNormOps.lean の
# ucDecompose）。Unicode の規則では文字列全体で並べ替えるので、分解の先頭が結合文字になる U+0F73・U+0F75・U+0F81 で結果が違う
def decompose(ns)
  ns.slice_before { |c| CCC.fetch(c, 0).zero? }.flat_map { |seg| reorder(seg.flat_map { |c| decomp(c) }) }
end

def pair(a, b)
  if a.between?(0x1100, 0x1112) && b.between?(0x1161, 0x1175) then 0xAC00 + ((a - 0x1100) * 21 + (b - 0x1161)) * 28
  elsif a.between?(0xAC00, 0xD7A3) && ((a - 0xAC00) % 28).zero? && b.between?(0x11A8, 0x11C2) then a + (b - 0x11A7)
  else COMP[[a, b]]
  end
end

def compose(ns)
  return ns if ns.empty?
  out = []
  st, acc, last = ns[0], [], 0
  ns.drop(1).each do |c|
    k = CCC.fetch(c, 0)
    if (acc.empty? || last < k) && (d = pair(st, c)) then st = d
    elsif k.zero?
      out.push(st, *acc)
      st, acc, last = c, [], 0
    else
      acc << c
      last = k
    end
  end
  out.push(st, *acc)
end

def norm(form, ns)
  ns = ns.flat_map { |c| COMPAT[c] || [c] } if %i[nfkc nfkd].include?(form)
  ns = decompose(ns)
  %i[nfc nfkc].include?(form) ? compose(ns) : ns
end

def gc_class(c)
  return (c - 0xAC00) % 28 == 0 ? 13 : 14 if c.between?(0xAC00, 0xD7A3)
  GCLASS.fetch(c, 0)
end

# 前の文字の分類 p と次の文字の分類 q の間で切らないか。ri: p までに地域記号が奇数個続く。pic: p までが「絵文字 Extend* ZWJ」。
# link: p までが「子音、間に連結子が1つ以上ある Extend・ZWJ」
def gc_join?(p, q, ri, pic, link)
  return q == 3 if p == 2
  return false if [1, 3].include?(p) || [1, 2, 3].include?(q)
  (p == 9 && [9, 10, 13, 14].include?(q)) || ([13, 10].include?(p) && [10, 11].include?(q)) ||
    ([14, 11].include?(p) && q == 11) || [4, 15, 17, 5, 6].include?(q) || p == 7 || (link && q == 16) || (pic && q == 12) || (p == 8 && q == 8 && ri)
end

def graphemes(ns)
  out = []
  p = nil
  ri = epic = pic = cons = link = false
  ns.each do |c|
    q = gc_class(c)
    if p && gc_join?(p, q, ri, pic, link) then out.last << c
    else out << [c]
    end
    ri = q == 8 && !(p == 8 && ri)
    pic = q == 5 && epic
    epic = q == 12 || ([4, 15, 17].include?(q) && epic)
    link = (q == 15 && cons) || ([4, 5].include?(q) && link)
    cons = q == 16 || ([4, 5, 15].include?(q) && cons)
    p = q
  end
  out
end

FORMS = %i[nfc nfd nfkc nfkd].freeze

def check(ns)
  s = ns.pack("U*")
  FORMS.each do |f|
    got = norm(f, ns)
    want = s.unicode_normalize(f).codepoints
    abort "unicode-norm-tables: #{f} of #{ns.map { |c| c.to_s(16) }}: #{got} != #{want}" unless got == want
    abort "unicode-norm-tables: normalized?(#{f}) of #{ns.map { |c| c.to_s(16) }}" unless s.unicode_normalized?(f) == (want == ns)
  end
  g = graphemes(ns)
  abort "unicode-norm-tables: graphemes of #{ns.map { |c| c.to_s(16) }}" unless g == s.grapheme_clusters.map(&:codepoints)
end

# 全部の文字（表のどれかに出る文字は1つずつ。ほかの文字はまとめて）
listed = [CANON, COMPAT, CCC, GCLASS].flat_map(&:keys).union(CANON.values.flatten, COMPAT.values.flatten, COMP.keys.flatten,
                                                         [0xAC00, 0xAC01, 0xAC1B, 0xAC1C, 0xD7A3]).uniq.sort
listed.each { |c| check([c]) }
(CPS - listed).each_slice(2000) { |cs| check(cs) }
COMP.each_key { |a, b| check([a, b]) }
# 分類の代表の3つ組（分類の組み合わせを全部）
reps = (0..17).filter_map { |n| n == 0 ? 0x61 : (c = GCLASS.key(n)) ? c : { 13 => 0xAC00, 14 => 0xAC01 }[n] }
reps.product(reps, reps) { |cs| g = graphemes(cs); abort "unicode-norm-tables: graphemes of #{cs}" unless g == cs.pack("U*").grapheme_clusters.map(&:codepoints) }
# 乱数の文字列: 結合文字・合成の材料・ハングル・書記素の分類に偏らせる
rnd = Random.new(1)
pools = [CCC.keys, COMP.keys.map(&:first), COMP.keys.map(&:last), CANON.keys, COMPAT.keys, (0x1100..0x1112).to_a,
         (0x1161..0x1175).to_a, (0x11A7..0x11C3).to_a, [0xAC00, 0xAC1C, 0xAC01, 0xD788], [0x61, 0x20, 13, 10],
         *[*1..12, 15, 16, 16, 17].map { |n| GCLASS.select { |_, v| v == n }.keys }, CPS]
(ARGV.include?("--update") ? 300_000 : 60_000).times { check(Array.new(rnd.rand(2..8)) { pools[rnd.rand(pools.size)].then { |q| q[rnd.rand(q.size)] } }) }

def hex(n) = format("0x%X", n)

def chunked(name, type, items, doc)
  parts = items.each_slice(64).to_a
  defs = parts.each_with_index.map do |part, i|
    body = part.each_slice(5).map { |s| "  #{s.join(', ')}" }.join(",\n")
    "private def #{name}#{i} : #{type} := [\n#{body}]\n"
  end
  "#{defs.join("\n")}\n/-- #{doc} -/\ndef #{name} : #{type} :=\n" +
    parts.each_index.map { |i| "#{name}#{i}" }.each_slice(8).map { |s| "  #{s.join(' ++ ')}" }.join(" ++\n") + "\n"
end

# 続く番号で値が同じものを (lo, hi, 値) にまとめる
def ranges(h)
  h.sort.slice_when { |(a, v), (b, w)| b != a + 1 || v != w }.map { |r| "(#{hex(r[0][0])}, #{hex(r[-1][0])}, #{r[0][1]})" }
end

lean = +<<~LEAN
  /-! # Unicode の正規化と書記素の表（生成物）

  harness/unicode_norm_tables.rb が CRuby #{RUBY_VERSION}（Unicode #{RbConfig::CONFIG['UNICODE_VERSION']}）から作った。手で編集しない
  （docs/decisions/2026-12-22-unicode-normalize.md）。読み方は `UnicodeNormOps.lean`。 -/

  namespace SpinelSem.UnicodeNormData

LEAN
entry = ->(h) { h.map { |c, v| "(#{hex(c)}, [#{v.map { |x| hex(x) }.join(', ')}])" } }
lean << chunked("canonTable", "List (Nat × List Nat)", entry.(CANON), "正準分解（最後まで分解したもの。ハングルの音節は番号の計算で分ける）") << "\n"
lean << chunked("compatTable", "List (Nat × List Nat)", entry.(COMPAT), "互換分解（正準分解は済んでいないことがある）") << "\n"
lean << chunked("compTable", "List (Nat × Nat × Nat)", COMP.map { |(a, b), c| "(#{hex(a)}, #{hex(b)}, #{hex(c)})" },
                "合成: 1つ目と2つ目の文字を合わせると3つ目の文字になる（ハングルは番号の計算）") << "\n"
lean << chunked("cccRanges", "List (Nat × Nat × Nat)", ranges(CCC), "結合クラス（0 でない文字の範囲とクラス）") << "\n"
lean << chunked("gcRanges", "List (Nat × Nat × Nat)", ranges(GCLASS), "書記素の分類（範囲と `gcClass` の番号）")
lean << "\nend SpinelSem.UnicodeNormData\n"

# 差分テストの式: 表に出る文字を、正規化の形ごとに、間に空白を入れて全部通す（書記素は合成の組と分類の代表）
esc = ->(cs) { cs.map { |c| format("\\u{%X}", c) }.join }
probe = +"# harness/unicode_norm_tables.rb の生成物（手で編集しない）。分解・合成の表にある文字を全部、正規化の形ごとに通す\n"
(CANON.keys | COMPAT.keys | CCC.keys).sort.each_slice(1500) do |cs|
  lit = esc.(cs.flat_map { |c| [c, 0x20] })
  FORMS.each { |f| probe << "puts \"#{lit}\".unicode_normalize(:#{f})\n" }
end
COMP.keys.each_slice(1000) { |ps| probe << "puts \"#{esc.(ps.flatten)}\".unicode_normalize\n" }
gc_reps = [*1..12, 15, 16, 17].flat_map { |n| ks = GCLASS.select { |_, v| v == n }.keys; [ks.first, ks.last] }.uniq + [0x61, 0xAC00, 0xAC01]
gc_reps.each_slice(8) do |as|
  probe << "p \"#{esc.(as.flat_map { |a| gc_reps.flat_map { |b| [a, b, 0x62] } })}\".grapheme_clusters.map { |g| g.codepoints.size }\n"
end

if ARGV.include?("--update")
  File.write(LEAN_OUT, lean)
  File.write(PROBE_OUT, probe)
  puts "unicode-norm-tables: #{LEAN_OUT} と #{PROBE_OUT} を作り直した"
else
  stale = { LEAN_OUT => lean, PROBE_OUT => probe }.reject { |f, s| File.exist?(f) && File.read(f, encoding: "UTF-8") == s }.keys
  abort "unicode-norm-tables: 作り直しが要る（ruby harness/unicode_norm_tables.rb --update）: #{stale.join(', ')}" unless stale.empty?
  puts "unicode-norm-tables: ok"
end
