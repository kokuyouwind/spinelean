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
  # `\p{…}` だけで書ける種類。表は ASCII の文字も持つ。名前は大文字・小文字と `_` を区別しない
  props = {
    %w[L Letter] => nil, %w[Lu Uppercase_Letter] => nil, %w[Ll Lowercase_Letter] => nil, %w[Lo Other_Letter] => nil, %w[M Mark] => nil,
    %w[N Number] => nil, %w[Nd Decimal_Number] => nil, %w[P Punctuation] => nil, %w[S Symbol] => nil, %w[Z Separator] => nil,
    %w[Latin] => nil, %w[Greek] => nil, %w[Cyrillic] => nil, %w[Han] => nil, %w[Hiragana] => nil, %w[Katakana] => nil, %w[Hangul] => nil,
    %w[Arabic] => nil, %w[Hebrew] => nil, %w[Thai] => nil, %w[Devanagari] => nil, %w[Emoji] => nil, %w[Emoji_Presentation] => nil,
    %w[Extended_Pictographic] => nil
  }
  whole = [*0..0x7F].pack("U*") + all
  props.each_key do |names|
    rs = []
    whole.scan(/\p{#{names[0]}}+/) { |run| run.each_codepoint { |c| rs.last && rs.last[1] == c - 1 ? rs.last[1] = c : rs << [c, c] } }
    names.each { |n| [n.downcase, n.delete("_")].each { |m| whole.scan(/\p{#{m}}/) == whole.scan(/\p{#{names[0]}}/) or abort "\\p{#{m}} が \\p{#{names[0]}} と違う" } }
    props[names] = rs
  end
  puts JSON.generate({ "props" => props.map { |ns, rs| [ns.map { |n| n.downcase.delete("_") }, rs] }, "version" => RUBY_VERSION, "unicode" => RbConfig::CONFIG["UNICODE_VERSION"], "kinds" => kinds })
RUBY

out, err, st = Open3.capture3({ "LC_ALL" => "C.UTF-8" }, CRUBY, "-W0", "-e", GEN)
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
  parts.each_index.map { |i| "#{k}#{i}" }.join(" ++ ")
end
data["kinds"].each { |k, rs| lean << "/-- `[[:#{k}:]]` -/\ndef #{k}Ranges : List (Nat × Nat) :=\n  #{ranges.(k, rs)}\n\n" }
props = data["props"].flat_map do |names, rs|
  lean << "private def #{names[0]}PropRanges : List (Nat × Nat) :=\n  #{ranges.("#{names[0]}Prop", rs)}\n\n"
  names.map { |n| "(\"#{n}\", #{names[0]}PropRanges)" }
end
lean << "/-- `\\p{名前}` だけで書ける種類の名前（小文字で、`_` を除いたもの）と、当たる文字（ASCII の文字も含む）の番号の範囲 -/\n" \
        "def propRanges : List (String × List (Nat × Nat)) :=\n  [#{props.each_slice(4).map { |ps| ps.join(", ") }.join(",\n   ")}]\n\n"
lean << "end SpinelSem.UnicodeCtypeData\n"

if ARGV.include?("--update")
  File.write(OUT, lean)
  puts "unicode-ctype-tables: #{OUT} を作り直した"
else
  abort "unicode-ctype-tables: 作り直しが要る（ruby harness/unicode_ctype_tables.rb --update）" unless File.exist?(OUT) && File.read(OUT, encoding: "UTF-8") == lean
  puts "unicode-ctype-tables: ok"
end
