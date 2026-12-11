# frozen_string_literal: true

# docs/coverage/ の生成物（features.md・spinel.md・bootstrap.md）から、Artifact「spinelean の対応状況一覧」が読む
# JSON（{rows, meta}）を作る（docs/decisions/2026-12-12-coverage-artifact.md）。
#
#   $CRUBY harness/coverage_artifact.rb   # make coverage-artifact。build/coverage-artifact/coverage.json に書く
#
# 試し書きは動かさない。make coverage-features・make coverage が書いた Markdown を読み直すだけなので数秒で終わる。
# 読んだ項目を足し直した数が features.md の要約の表と合わないときは、Markdown の形が変わったとみなして止まる。
#
# Artifact に載せる手順（Artifact の tool が要るので、このスクリプトではなくスレッドが行う）:
#   1. Artifact の tool の upload_asset で coverage.json を足し、返った url（/_blob/...）を控える
#   2. db_write で datasets/coverage を update する: source.url をその url に、description を下の「入力」と同じ内容に、
#      updated を {at: いまの時刻（ISO・Z つき）, by: "Claude"} にする（ifVersion は db_get で読んだもの）
#   3. db_get で data/users/me/check と runs を読み、ページが動いているかを見る

require "fileutils"
require "json"

ROOT = File.expand_path("..", __dir__)
COV = File.join(ROOT, "docs", "coverage")
OUT = File.join(ROOT, "build", "coverage-artifact", "coverage.json")
STATUS = %w[済 一部 未 数えられず].push("Spinel で動かず").freeze
# features.md の要約の表で ⚪ にまとめている状態
GRAY = ["数えられず", "Spinel で動かず"].freeze

# Markdown の表の1行を列に分ける（feature_coverage.rb の cell は | を \| にしている）
def cells(line) = line.strip.delete_prefix("|").delete_suffix("|").split(/(?<!\\)\|/).map { _1.strip.gsub("\\|", "|") }

def unquote(s) = s[/\A`(.*)`\z/, 1] || s

def features(path)
  rows = []
  summary = {}
  section = group = nil
  File.foreach(path, chomp: true, encoding: "UTF-8") do |line|
    case line
    when /\A## (.+)\z/ then section = $1
                            group = nil
    when %r{\A<details><summary><b>(.+?)</b>} then group = $1
    when %r{\A</details>} then group = nil
    when /\A\| / then
      c = cells(line)
      next if c[0].empty? || c[0].start_with?("---") || %w[項目 メソッド].include?(c[0])

      if group
        status = c[1].sub(/\A\S+ /, "")
        raise "#{path}: 知らない状態 #{c[1]}（#{line}）" unless STATUS.include?(status)

        pass, total = c[2].split(" / ").map { Integer(_1) }
        example, reason = section == "文法要素" ? ["", c[3]] : (c[3].match(/\A`(.*?)` (.*)\z/)&.captures || ["", c[3]])
        rows << { "section" => section, "group" => group, "item" => section == "文法要素" ? c[0] : unquote(c[0]),
                  "status" => status, "pass" => pass, "total" => total, "example" => example, "reason" => reason }
      elsif section.nil?
        summary[c[0]] = c
      end
    end
  end
  [rows, summary]
end

# make coverage の生成物の最初の表（分類と件数）
def corpus(path, group)
  File.read(path, encoding: "UTF-8").scan(/^\| (一致|不一致|仕様差|fuel 切れ|意味論の対象外|読めない|合計) \| (\d+) \|/).map do |k, n|
    { "section" => "テスト集", "group" => group, "item" => k, "status" => "", "pass" => n.to_i, "total" => 0, "example" => "", "reason" => "" }
  end
end

def pct(pass, total) = total.zero? ? "—" : format("%.1f%%", 100.0 * pass / total)

# 読んだ項目から作り直した要約が features.md の要約の表と同じか
def check!(rows, summary)
  raise "features.md の要約の表が読めない" if summary.empty?

  summary.each do |sec, c|
    rs = rows.select { _1["section"] == sec }
    pass = rs.sum { _1["pass"] }
    total = rs.sum { _1["total"] }
    count = ->(*st) { rs.count { st.include?(_1["status"]) }.to_s }
    got = [sec, pct(pass, total), c[2], count.("済"), count.("一部"), count.("未"), count.(*GRAY)]
    raise "features.md の #{sec} の要約が項目の合計と合わない: 表 #{c.inspect}・項目 #{got.inspect}" unless got == c
  end
end

rows, summary = features(File.join(COV, "features.md"))
check!(rows, summary)
tests = corpus(File.join(COV, "spinel.md"), "Spinel のテスト") + corpus(File.join(COV, "bootstrap.md"), "CRuby の bootstraptest")
raise "spinel.md・bootstrap.md の表が読めない" unless tests.size == 14

versions = File.read(File.join(COV, "features.md"), encoding: "UTF-8")[/Spinel: .*?CRuby: [^\s。]+/]
commit = `git -C #{ROOT} log -1 --format='%h %cs' -- docs/coverage`.strip
input = "spinelean の docs/coverage/（最後に変えたコミット #{commit}）。#{versions}。" \
        "メソッドの一覧は Spinel の src/builtin_arity.inc、文法要素は Spinel の README の Supported Ruby Features"
meta = [
  { "label" => "coverage_artifact.rb", "value" => File.read(__FILE__, encoding: "UTF-8"), "type" => "code", "lang" => "ruby" },
  { "label" => "入力", "value" => input },
]
File.write(OUT.tap { FileUtils.mkdir_p(File.dirname(_1)) }, JSON.generate({ "rows" => rows + tests, "meta" => meta }))
puts "#{OUT.delete_prefix("#{ROOT}/")} を書きました（#{rows.size} 項目・#{summary.keys.join("・")}）"
puts "入力: #{input}"
