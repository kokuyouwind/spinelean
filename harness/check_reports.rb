#!/usr/bin/env ruby
# frozen_string_literal: true

# reports/*.md（Spinel への報告候補の下書き）が reports/README.md の一覧に1つずつ載っているかの検査（段階37）。
# 一覧の表（「すべての下書き」）の行の下書き名と、束の表の名前が、ファイルと食い違っていたら終了ステータス 1。
# tests/programs の `# spinel-bug: reports/X.md` と harness/fuzz.rb の `report:` が指す下書きがあるかも確かめる。

root = File.expand_path("..", __dir__)
files = Dir[File.join(root, "reports", "*.md")].map { |f| File.basename(f, ".md") }.reject { |n| n == "README" }.sort
readme = File.read(File.join(root, "reports", "README.md"), encoding: "UTF-8")

errors = []
rows = readme[/^## すべての下書き.*?(?=^## )/m].to_s.scan(/^\| (\d{4}-\d{2}-\d{2}-[^ |]+) \|/).flatten
errors << "一覧に重複: #{rows.tally.select { |_, c| c > 1 }.keys.join(", ")}" if rows.uniq.size != rows.size
(files - rows).each { |n| errors << "一覧にない下書き: #{n}" }
(rows - files).each { |n| errors << "ファイルがない一覧の行: #{n}" }

# 束の表に出てくる名前（日付なしの末尾）も、下書きのどれかに対応していること
bundles = readme[/^\| 束 \|.*?(?=^おすすめ)/m].to_s
bundled = bundles.scan(/^\| T\d+ \|[^|]*\|[^|]*\| ([^|]*) \|/).flatten.flat_map { |s| s.split(",").map(&:strip) }
bundled.each do |name|
  errors << "束の表の名前に対応する下書きがない: #{name}" unless files.any? { |f| f.end_with?("-#{name}") }
end
files.each do |f|
  errors << "束に入っていない下書き: #{f}" unless bundled.any? { |n| f.end_with?("-#{n}") }
end
errors << "束に重複: #{bundled.tally.select { |_, c| c > 1 }.keys.join(", ")}" if bundled.uniq.size != bundled.size

refs = Dir[File.join(root, "tests", "programs", "*.rb")].flat_map { |f| File.read(f, encoding: "UTF-8").scan(%r{# spinel-bug: reports/(\S+)\.md}).flatten }
refs += File.read(File.join(root, "harness", "fuzz.rb"), encoding: "UTF-8").scan(%r{report: "reports/([^"]+)\.md"}).flatten
(refs.uniq - files).each { |n| errors << "参照先の下書きがない: reports/#{n}.md" }

if errors.empty?
  puts "check_reports: ok (#{files.size} drafts, #{bundles.scan(/^\| T\d+ /).size} bundles)"
else
  warn errors.map { |e| "check_reports: #{e}" }
  exit 1
end
