#!/usr/bin/env ruby
# frozen_string_literal: true

# 並行する変更がぶつかりにくい形を保っているかの検査（make check の layout-check。docs/decisions/2026-12-06-conflict-free-layout.md）。
#
#   ruby scripts/layout_check.rb            # 検査する
#   ruby scripts/layout_check.rb --modules  # lean/SpinelSem/*.lean の見出しの一覧を出す（CLAUDE.md のファイルごとの説明の代わり）
#
# 1. 一覧のファイル（lean/SpinelSem.lean の import、harness/targets.txt の行）が名前の順に並んでいる。
#    末尾に足す決まりだと、並べて足す2つの変更が必ず同じ場所でぶつかる
# 2. lean/SpinelSem/*.lean のそれぞれが、先頭の `/-!` に `# 見出し` を持つ
# 3. 閉じた記録（scripts/frozen-docs.sha256 に並べたもの）が変わっていない
# 4. Makefile の `.PHONY` が1行に1つ
# 5. リポジトリのファイルが、外から開けないページ（claude.ai の Artifact やセッション）へのリンクを持たない。
#    公開する文書から読めない参照を残さないため
# 6. Spinel への報告候補の下書き（reports/）を置かない。下書きは private リポジトリ spinel-bug-reports に置く
#    （docs/decisions/2026-12-07-bug-reports-repo.md）

require "digest"

ROOT = File.expand_path("..", __dir__)
def rd(rel) = File.read(File.join(ROOT, rel), encoding: "UTF-8")

def module_title(path)
  src = File.read(path, encoding: "UTF-8")
  doc = src[%r{^/-!(.*?)-/}m, 1] or return nil
  doc[/^\s*# (.+)$/, 1]&.strip
end

lean_files = Dir[File.join(ROOT, "lean", "SpinelSem", "*.lean")].sort

if ARGV.include?("--modules")
  lean_files.each { |f| puts "#{File.basename(f).ljust(32)} #{module_title(f)}" }
  exit
end

errors = []

def unsorted(keys) = keys.each_cons(2).find { |a, b| a >= b }

imports = rd("lean/SpinelSem.lean").lines.map(&:strip).reject(&:empty?)
bad = imports.reject { _1.start_with?("import ") }
errors << "lean/SpinelSem.lean に import 以外の行: #{bad.first}" unless bad.empty?
if (pair = unsorted(imports))
  errors << "lean/SpinelSem.lean の import が名前の順でない（重複を含む）: #{pair.join(' / ')}"
end

targets = rd("harness/targets.txt").lines.map(&:strip).reject { _1.empty? || _1.start_with?("#") }
if (pair = unsorted(targets.map { _1.split.first }))
  errors << "harness/targets.txt の行がパスの順でない（重複を含む）: #{pair.join(' / ')}"
end
mods = targets.map { _1.split[1] }
errors << "harness/targets.txt のモジュール名が重複: #{mods.tally.select { |_, c| c > 1 }.keys.join(', ')}" if mods.uniq.size != mods.size

lean_files.each do |f|
  errors << "lean/SpinelSem/#{File.basename(f)} の先頭に `/-! # 見出し -/` がない（ファイルの役割はそこに書く）" unless module_title(f)
end

rd("scripts/frozen-docs.sha256").each_line do |l|
  sum, rel = l.split
  next unless rel

  actual = Digest::SHA256.hexdigest(File.binread(File.join(ROOT, rel)))
  next if actual == sum

  errors << "#{rel} は閉じた記録なので変えない。新しい記録は docs/trust-boundary/changes/ に1ファイルで書く" \
            "（閉じた記録の誤りを直すときだけ、scripts/frozen-docs.sha256 も直す）"
end

rd("Makefile").scan(/^\.PHONY:(.*)$/).flatten.each do |names|
  errors << "Makefile の .PHONY は1行に1つ（規則の直前に置く）: #{names.strip}" if names.split.size != 1
end

PRIVATE_LINK = %r{claude\.ai/(?:artifact|code|chat|project)}
tracked = IO.popen(["git", "-C", ROOT, "ls-files", "-z"], &:read).split("\0")
tracked.each do |rel|
  path = File.join(ROOT, rel)
  next unless File.file?(path)

  src = File.binread(path)
  next if src.include?("\0")

  src.each_line.with_index(1) do |line, no|
    errors << "#{rel}:#{no} に外から開けないリンク（claude.ai）がある。内容を本文に書くか、リンクを消す" if line.match?(PRIVATE_LINK)
  end
end

if tracked.any? { _1.start_with?("reports/") }
  errors << "reports/ に下書きがある。Spinel への報告候補の下書きは private リポジトリ spinel-bug-reports の reports/ に置く" \
            "（docs/decisions/2026-12-07-bug-reports-repo.md）"
end

if errors.empty?
  puts "layout-check: ok (#{imports.size} imports, #{targets.size} targets, #{lean_files.size} modules)"
else
  warn errors.map { "layout-check: #{_1}" }
  exit 1
end
