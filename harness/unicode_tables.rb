# frozen_string_literal: true

# Unicode の大文字・小文字の表と、inspect でそのまま書ける文字の表を、固定した CRuby から作る
# （docs/decisions/2026-12-18-utf8-case-inspect.md。make check の unicode-tables）。
#
# 意味論の lean/SpinelSem/UnicodeData.lean（生成物。手で編集しない）と、それを全文字で確かめる差分テストの式
# tests/utf8_probes/case_all.txt を作る。表は1文字ずつの写し（upcase・downcase・capitalize・swapcase・downcase(:fold)）で、
# 文字列の写しは1文字ずつの写しをつないだもの（capitalize は先頭だけ capitalize、残りは downcase）。
# その読み方が CRuby の文字列の写しと同じことを、乱数で作った文字列で確かめてから書き出す。
#
#   ruby harness/unicode_tables.rb           # 検査（生成物が CRuby から作り直したものと同じか）
#   ruby harness/unicode_tables.rb --update  # 作り直す（CRuby の版を変えたとき）

ROOT = File.expand_path("..", __dir__)
CRUBY = ENV.fetch("CRUBY") { abort "CRUBY が未設定" }
LEAN_OUT = File.join(ROOT, "lean", "SpinelSem", "UnicodeData.lean")
PROBE_OUT = File.join(ROOT, "tests", "utf8_probes", "case_all.txt")

# 表は CRuby の中で作る（このスクリプトを動かす ruby が固定した CRuby とは限らないので）。`inspect` はロケールで変わるので C.UTF-8 で動かす
GEN = <<~'RUBY'
  require "json"
  cps = (0..0x10FFFF).reject { |c| (0xD800..0xDFFF).cover?(c) }
  str = ->(c) { c.chr(Encoding::UTF_8) }
  ops = { "up" => :upcase, "down" => :downcase, "title" => :capitalize, "swap" => :swapcase }
  maps = ops.transform_values { |m| cps.to_h { |c| [c, str.(c).send(m).codepoints] } }
  maps["fold"] = cps.to_h { |c| [c, str.(c).downcase(:fold).codepoints] }
  # inspect で \u にしない ASCII でない文字
  print = cps.select { |c| c >= 128 && (s = str.(c)).inspect == "\"#{s}\"" }
  # 1文字ずつの写しをつないだものが文字列の写しと同じか（大文字・小文字のどれかを持つ文字と ASCII から作った文字列で）
  cased = cps.select { |c| maps.any? { |_, m| m[c] != [c] } }
  pool = cased + (32..126).to_a
  rnd = Random.new(1)
  per = ->(cs, m) { cs.flat_map { |c| maps[m][c] } }
  2000.times do
    cs = Array.new(rnd.rand(1..6)) { pool[rnd.rand(pool.size)] }
    s = cs.pack("U*")
    want = {
      "upcase" => per.(cs, "up"), "downcase" => per.(cs, "down"), "swapcase" => per.(cs, "swap"),
      "capitalize" => maps["title"][cs[0]] + per.(cs.drop(1), "down"), "fold" => per.(cs, "fold")
    }
    got = {
      "upcase" => s.upcase, "downcase" => s.downcase, "swapcase" => s.swapcase, "capitalize" => s.capitalize,
      "fold" => s.downcase(:fold)
    }
    want.each { |k, w| abort "#{k} of #{s.inspect}: #{got[k].inspect} != #{w.pack('U*').inspect}" unless got[k].codepoints == w }
    t = cs.map { |c| pool[rnd.rand(pool.size)] }.pack("U*")
    fold_eq = per.(cs, "fold") == per.(t.codepoints, "fold")
    abort "casecmp? #{s.inspect} #{t.inspect}" unless s.casecmp?(t) == fold_eq
  end
  puts JSON.generate({ "version" => RUBY_VERSION, "unicode" => RbConfig::CONFIG["UNICODE_VERSION"],
                       "maps" => maps.transform_values { |m| m.reject { |c, v| v == [c] }.to_a }, "print" => print,
                       "cased" => cased })
RUBY

require "json"
require "open3"

out, err, st = Open3.capture3({ "LC_ALL" => "C.UTF-8" }, CRUBY, "-e", GEN)
abort "unicode-tables: #{CRUBY} で表を作れない: #{err}" unless st.success?
data = JSON.parse(out)
maps = data["maps"].transform_values(&:to_h).transform_keys(&:to_sym)

# 1文字が1文字に写るものを (lo, hi, step, delta) にまとめる: lo から hi まで step おきの文字の番号に delta を足す
def runs(pairs)
  rs = []
  pairs.each do |c, d|
    r = rs.last
    if r && r[3] == d && (r[2] ? c - r[1] == r[2] : c - r[1] <= 2)
      r[2] ||= c - r[1]
      r[1] = c
    else
      rs << [c, c, nil, d]
    end
  end
  rs.map { |lo, hi, step, d| [lo, hi, step || 1, d] }
end

# 写しの表: map（変わる文字だけを持つ）の写し方が base の写し方（base が nil なら写さない）と違う文字だけを持つ。
# base で変わり map で変わらない文字（Cherokee の大文字の downcase(:fold) など）も違う文字に入る
def table(map, base)
  keys = base ? map.keys | base.keys : map.keys
  diff = keys.to_h { |c| [c, map.fetch(c, [c])] }.reject { |c, v| v == (base ? base.fetch(c, [c]) : [c]) }.sort
  single = diff.select { |_, v| v.size == 1 }.map { |c, v| [c, v[0] - c] }
  multi = diff.reject { |_, v| v.size == 1 }
  [runs(single), multi]
end

# swapcase の基本は「downcase で変わるなら downcase、そうでなければ upcase」。違う文字だけを例外に持つ
swap_base = maps[:swap].keys.union(maps[:up].keys, maps[:down].keys).to_h do |c|
  d = maps[:down].fetch(c, [c])
  [c, d == [c] ? maps[:up].fetch(c, [c]) : d]
end
tables = {
  "upper" => [table(maps[:up], nil), "`upcase`"],
  "lower" => [table(maps[:down], nil), "`downcase`"],
  "title" => [table(maps[:title], maps[:up]), "`capitalize` の先頭の文字。ここにない文字は `upcase` と同じ"],
  "swap" => [table(maps[:swap], swap_base),
             "`swapcase`。ここにない文字は、`downcase` で変わるなら `downcase`、そうでなければ `upcase` と同じ"],
  "fold" => [table(maps[:fold], maps[:down]), "`downcase(:fold)`（`casecmp?`）。ここにない文字は `downcase` と同じ"]
}

# 書き出す表を UnicodeCaseOps.lean（ucLookup・ucUpper など）と同じ読み方で読み、全部の文字で元の写しに戻るかを確かめる
# （ucLookup は2文字以上の表を先に引き、次に (lo, hi, step, delta) を前から順に探す。最初に当たったものを使うので、展開では先のものを残す）
def expand((rs, multi))
  h = multi.to_h
  rs.each { |lo, hi, st, d| (lo..hi).step(st) { |n| h[n] ||= [n + d] } }
  h
end
ex = tables.transform_values { |(t, _)| expand(t) }
uc = {}
uc[:up] = ->(c) { ex["upper"][c] || [c] }
uc[:down] = ->(c) { ex["lower"][c] || [c] }
uc[:title] = ->(c) { ex["title"][c] || uc[:up].(c) }
uc[:swap] = ->(c) { ex["swap"][c] || (uc[:down].(c) == [c] ? uc[:up].(c) : uc[:down].(c)) }
uc[:fold] = ->(c) { ex["fold"][c] || uc[:down].(c) }
(0..0x10FFFF).each do |c|
  next if (0xD800..0xDFFF).cover?(c)
  uc.each { |k, f| abort "unicode-tables: #{k} of U+#{format('%X', c)} を表から読み直せない" unless f.(c) == maps[k].fetch(c, [c]) }
end

def hex(n) = format("0x%X", n)

def chunked(name, type, items, doc)
  parts = items.each_slice(64).to_a
  parts = [[]] if parts.empty?
  defs = parts.each_with_index.map do |part, i|
    body = part.each_slice(4).map { |s| "  #{s.join(', ')}" }.join(",\n")
    "private def #{name}#{i} : #{type} := [\n#{body}]\n"
  end
  "#{defs.join("\n")}\n/-- #{doc} -/\ndef #{name} : #{type} :=\n  #{parts.each_index.map { |i| "#{name}#{i}" }.join(' ++ ')}\n"
end

print_ranges = data["print"].slice_when { |a, b| b != a + 1 }.map { |r| [r.first, r.last] }
lean = +<<~LEAN
  /-! # Unicode の大文字・小文字と inspect の表（生成物）

  harness/unicode_tables.rb が CRuby #{data['version']}（Unicode #{data['unicode']}）から作った。手で編集しない
  （docs/decisions/2026-12-18-utf8-case-inspect.md）。読み方は `UnicodeCaseOps.lean`。
  - `*Runs`: `(lo, hi, step, delta)` の並び。lo から hi まで step おきの文字は、番号に delta を足した1文字に写る
  - `*Multi`: 2文字以上に写る文字と、写った先の文字の番号
  - `printRanges`: `inspect` が `\\u` にせずそのまま書く、ASCII でない文字の番号の範囲 -/

  namespace SpinelSem.UnicodeData

LEAN
tables.each do |name, ((rs, multi), doc)|
  lean << chunked("#{name}Runs", "List (Nat × Nat × Nat × Int)",
                  rs.map { |lo, hi, step, d| "(#{hex(lo)}, #{hex(hi)}, #{step}, #{d})" }, "#{doc}（1文字に写るもの）")
  lean << "\n"
  lean << chunked("#{name}Multi", "List (Nat × List Nat)",
                  multi.map { |c, v| "(#{hex(c)}, [#{v.map { |x| hex(x) }.join(', ')}])" }, "#{doc}（2文字以上に写るもの）")
  lean << "\n"
end
lean << chunked("printRanges", "List (Nat × Nat)", print_ranges.map { |a, b| "(#{hex(a)}, #{hex(b)})" },
                "`inspect` がそのまま書く ASCII でない文字の範囲")
lean << "\nend SpinelSem.UnicodeData\n"

# 差分テストの式: 大文字・小文字のどれかを持つ ASCII でない文字を全部、写し方ごとに通す
cased = data["cased"].select { |c| c >= 128 }.pack("U*").chars
probe = +"# harness/unicode_tables.rb の生成物（手で編集しない）。大文字・小文字のどれかを持つ ASCII でない文字を全部通す\n"
cased.each_slice(120) do |cs|
  lit = cs.join
  %w[upcase downcase capitalize swapcase].each { |m| probe << "puts \"#{lit}\".#{m}\n" }
  probe << "p \"#{lit}\".casecmp?(\"#{lit}\".upcase)\n"
  probe << "p \"#{lit}\".upcase.casecmp?(\"#{lit}\".downcase)\n"
end
# inspect: そのまま書く範囲と \\u にする範囲の端
edges = print_ranges.flat_map { |a, b| [a - 1, a, b, b + 1] }.uniq.select { |c| c >= 128 && c <= 0x10FFFF && !(0xD800..0xDFFF).cover?(c) }
edges.each_slice(60) { |cs| probe << "p #{cs.map { |c| format('\\u{%X}', c) }.join.then { |x| "\"#{x}\"" }}\n" }

if ARGV.include?("--update")
  File.write(LEAN_OUT, lean)
  File.write(PROBE_OUT, probe)
  puts "unicode-tables: #{LEAN_OUT} と #{PROBE_OUT} を作り直した"
else
  stale = { LEAN_OUT => lean, PROBE_OUT => probe }.reject { |f, s| File.exist?(f) && File.read(f, encoding: "UTF-8") == s }.keys
  abort "unicode-tables: 作り直しが要る（ruby harness/unicode_tables.rb --update）: #{stale.join(', ')}" unless stale.empty?
  puts "unicode-tables: ok"
end
