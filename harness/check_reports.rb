#!/usr/bin/env ruby
# frozen_string_literal: true

# reports/*.md（Spinel への報告候補の下書き）の検査（段階37。2026-12-06 から束と優先度は下書きの先頭に書く。
# docs/decisions/2026-12-06-conflict-free-layout.md）。
#
#   ruby harness/check_reports.rb          # 検査する（make check の reports-check）
#   ruby harness/check_reports.rb --list   # 束ごとの下書きの一覧を Markdown の表で出す
#
# 下書きの先頭に `> 束: Tn・優先度: X` があり、その束が reports/README.md の束の表にあること、表の束にはどれか下書きがあることを確かめる。
# tests/programs の `# spinel-bug: reports/X.md` と harness/fuzz.rb の `report:` が指す下書きがあるかも確かめる。

require_relative "report_meta"

root = File.expand_path("..", __dir__)
drafts = ReportMeta.load(root)
readme = File.read(File.join(root, "reports", "README.md"), encoding: "UTF-8")
bundles = readme.scan(/^\| (T\d+) \| ([SABC]) \| ([^|\n]*) \|/).to_h { |t, pr, title| [t, { priority: pr, title: title.strip }] }

regress = Hash.new { |h, k| h[k] = [] }
Dir[File.join(root, "tests", "programs", "*.rb")].sort.each do |f|
  File.read(f, encoding: "UTF-8").scan(%r{# spinel-bug: reports/(\S+)\.md}).flatten.each { regress[_1] << File.basename(f, ".rb") }
end
fuzz = Hash.new { |h, k| h[k] = [] }
File.read(File.join(root, "harness", "fuzz.rb"), encoding: "UTF-8").scan(/id: "([\w+-]+)"[^}]*?report: "reports\/([^"]+)\.md"/m)
    .each { |id, name| fuzz[name] << id }

if ARGV.include?("--list")
  bundles.each do |t, b|
    members = drafts.select { |_, d| d[:bundle] == t }
    puts "## #{t}（#{b[:priority]}）#{b[:title]}", "",
         "| 下書き | 優先度 | 題 | 回帰 | 分類 |", "|---|---|---|---|---|"
    members.each do |name, d|
      puts "| #{name} | #{d[:priority]} | #{d[:title]} | #{regress[name].join(', ')} | #{fuzz[name].join(', ')} |"
    end
    puts
  end
  exit
end

errors = []
drafts.each do |name, d|
  if d[:bundle].nil?
    errors << "下書きの先頭（--- より前）に `> 束: Tn・優先度: X` がない: #{name}"
  elsif !bundles.key?(d[:bundle])
    errors << "reports/README.md の束の表にない束: #{name} の #{d[:bundle]}"
  end
end
(bundles.keys - drafts.values.map { _1[:bundle] }).each { errors << "下書きのない束: #{_1}" }

refs = regress.keys
refs += File.read(File.join(root, "harness", "fuzz.rb"), encoding: "UTF-8").scan(%r{report: "reports/([^"]+)\.md"}).flatten
(refs.uniq - drafts.keys).each { |n| errors << "参照先の下書きがない: reports/#{n}.md" }

if errors.empty?
  puts "check_reports: ok (#{drafts.size} drafts, #{bundles.size} bundles)"
else
  warn errors.map { |e| "check_reports: #{e}" }
  exit 1
end
