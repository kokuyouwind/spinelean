# frozen_string_literal: true

# 正規表現の `[[:alpha:]]`・`\p{Alpha}`・`\b` が見る文字の種類の表 lean/SpinelSem/UnicodeCtypeData.lean を、固定した CRuby から作る・照合する
# （docs/decisions/2026-12-25-regexp-unicode.md。make check の unicode-ctype-tables）。表は ASCII でない文字の番号の範囲だけを持つ（`\p{…}` だけで書ける
# 種類の表は ASCII の文字も）。
# ASCII の文字の答え（RegexOps.lean の reCtypeAscii）は harness/regexp_syntax_check.rb が CRuby と比べる。
#
#   ruby harness/unicode_ctype_tables.rb           # 検査
#   ruby harness/unicode_ctype_tables.rb --update  # 作り直す（CRuby の版を変えたとき）

require "json"
require "open3"

ROOT = File.expand_path("..", __dir__)
CRUBY = ENV.fetch("CRUBY") { abort "CRUBY が未設定" }
# CRuby の enc/unicode の name2ctype.h が持つ名前の全部。`-` の前は表を作る種類（1行に1つ、別名を並べる）、後ろは名前だけ知っているもの
NAMES = File.join(ROOT, "harness", "unicode_property_names.txt")
OUT = File.join(ROOT, "lean", "SpinelSem", "UnicodeCtypeData.lean")

# 1文字ずつ聞くと遅いので、全部の文字をつないだ文字列から、続けて当たる部分を取り出す
GEN = <<~'RUBY'
  require "json"
  all = [*0x80..0xD7FF, *0xE000..0x10FFFF].pack("U*")
  kinds = %w[alpha digit lower upper punct space blank cntrl graph word].to_h do |k|
    rs = []
    all.scan(/[[:#{k}:]]+/) do |run|
      run.each_codepoint { |c| rs.last && rs.last[1] == c - 1 ? rs.last[1] = c : rs << [c, c] }
    end
    [k, rs]
  end
  # 表を持たない種類は、ほかの種類から決まる（RegexOps.lean の reCtypeHit）
  same = ->(a, b) { all.scan(a).join == all.scan(b).join }
  same.(/[[:alnum:]]/, /[[:alpha:][:digit:]]/) && same.(/[[:print:]]/, /[[:graph:][:blank:]]/) && !all.match?(/[[:xdigit:][:ascii:]]/) or abort "種類どうしの関係が変わった"
  kinds.each_key { |k| same.(/[[:#{k}:]]/, /\p{#{k}}/) or abort "[[:#{k}:]] と \\p{#{k}} が違う" }
  # `\p{…}` だけで書ける種類。表は ASCII の文字も持つ。名前は大文字・小文字と空白・`-`・`_` を区別しない
  lines = File.readlines(ARGV[0], chomp: true)
  read, rest = lines[0...lines.index("-")].map(&:split), lines[(lines.index("-") + 1)..]
  rest.each { |n| Regexp.new("\\p{#{n}}") }
  whole = [*0..0x7F].pack("U*") + all
  runs = lambda do |name|
    rs = []
    whole.scan(/\p{#{name}}+/) do |run|
      a, b = run.ord, run[-1].ord
      # サロゲートの前後はつながって見えるので、分ける
      b - a + 1 == run.size ? rs << [a, b] : rs << [a, 0xD7FF] << [0xE000, b]
    end
    rs
  end
  # 1つの名前に 50 ミリ秒ほどかかるので、4つに分けて同時に調べる
  props = read.each_slice((read.size / 4.0).ceil).map do |part|
    r, w = IO.pipe
    fork do
      r.close
      w.write(Marshal.dump(part.map { |ns| rs = runs.(ns[0]); ns.drop(1).each { |n| runs.(n) == rs or abort "\\p{#{n}} が \\p{#{ns[0]}} と違う" }; [ns, rs] }))
    end
    w.close
    r
  end.flat_map { |r| Marshal.load(r.read) }
  Process.waitall.all? { |_, s| s.success? } or abort
  puts JSON.generate({ "props" => props, "rest" => rest, "version" => RUBY_VERSION, "unicode" => RbConfig::CONFIG["UNICODE_VERSION"], "kinds" => kinds })
RUBY

out, err, st = Open3.capture3({ "LC_ALL" => "C.UTF-8" }, CRUBY, "-W0", "-e", GEN, NAMES)
abort "unicode-ctype-tables: #{CRUBY} で表を作れない: #{err}" unless st.success?
data = JSON.parse(out)

lean = +<<~LEAN
  /-! # Unicode の文字の種類の表（生成物）

  harness/unicode_ctype_tables.rb が CRuby #{data["version"]}（Unicode #{data["unicode"]}）から作った。手で編集しない
  （docs/decisions/2026-12-25-regexp-unicode.md）。正規表現の `[[:名前:]]` に当たる、ASCII でない文字の番号の範囲 -/

  namespace SpinelSem.UnicodeCtypeData

LEAN
ranges = lambda do |k, rs|
  parts = rs.each_slice(64).to_a
  parts.each_with_index do |part, i|
    body = part.each_slice(6).map { |s| "  #{s.map { |a, b| format("(0x%X, 0x%X)", a, b) }.join(", ")}" }.join(",\n")
    lean << "private def #{k}#{i} : List (Nat × Nat) := [\n#{body}]\n\n"
  end
  parts.empty? ? "[]" : parts.each_index.map { |i| "#{k}#{i}" }.join(" ++ ")
end
data["kinds"].each { |k, rs| lean << "/-- `[[:#{k}:]]` -/\ndef #{k}Ranges : List (Nat × Nat) :=\n  #{ranges.(k, rs)}\n\n" }
props = data["props"].flat_map do |names, rs|
  lean << "private def #{names[0]}PropRanges : List (Nat × Nat) :=\n  #{ranges.("#{names[0]}Prop", rs)}\n\n"
  names.map { |n| "(\"#{n}\", #{names[0]}PropRanges)" }
end
lean << "/-- CRuby が知っている `\\p{…}` の名前のうち、表を持たないもの（正規表現を読まない。どこにもない名前は RegexpError） -/\n" \
        "def propOther : List String :=\n  [#{data["rest"].each_slice(8).map { |ns| ns.map(&:dump).join(", ") }.join(",\n   ")}]\n\n"
lean << "/-- `\\p{名前}` だけで書ける種類の名前（小文字で、空白・`-`・`_` を除いたもの）と、当たる文字（ASCII の文字も含む）の番号の範囲 -/\n" \
        "def propRanges : List (String × List (Nat × Nat)) :=\n  [#{props.each_slice(4).map { |ps| ps.join(", ") }.join(",\n   ")}]\n\n"
lean << "end SpinelSem.UnicodeCtypeData\n"

if ARGV.include?("--update")
  File.write(OUT, lean)
  puts "unicode-ctype-tables: #{OUT} を作り直した"
else
  abort "unicode-ctype-tables: 作り直しが要る（ruby harness/unicode_ctype_tables.rb --update）" unless File.exist?(OUT) && File.read(OUT, encoding: "UTF-8") == lean
  puts "unicode-ctype-tables: ok"
end
