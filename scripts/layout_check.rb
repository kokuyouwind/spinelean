#!/usr/bin/env ruby
# frozen_string_literal: true

# 並行する変更がぶつかりにくい形を保っているかの検査（make check の layout-check。docs/decisions/2026-12-06-conflict-free-layout.md）。
#
#   ruby scripts/layout_check.rb            # 検査する
#   ruby scripts/layout_check.rb --modules  # lean/SpinelSem/*.lean の見出しの一覧を出す（CLAUDE.md のファイルごとの説明の代わり）
#   ruby scripts/layout_check.rb --harness  # harness/*.rb の最初のコメントの一覧を出す（同上）
#
# 1. 一覧（lean/SpinelSem.lean の import、harness/targets.txt の行、Makefile の検査の組、harness/source_rewrite.rb の読み込み）が名前の順に並んでいる。
#    末尾に足す決まりだと、並べて足す2つの変更が必ず同じ場所でぶつかる
# 2. lean/SpinelSem/*.lean のそれぞれが、先頭の `/-!` に `# 見出し` を持つ
# 3. 閉じた記録（scripts/frozen-docs.sha256 に並べたもの）が変わっていない
# 4. Makefile の `.PHONY` が1行に1つ
# 5. リポジトリのファイルが、外から開けないページ（claude.ai の Artifact やセッション）へのリンクを持たない。
#    公開する文書から読めない参照を残さないため
# 6. Spinel への報告候補の下書き（reports/）を置かない。下書きは非公開の Artifact「Spinel バグ報告の下書き」に置く
#    （docs/decisions/2026-12-07-bug-reports-artifact.md）
# 7. 1行に並べて書き足していたものが、1行に1つになっている（docs/decisions/2026-12-24-conflict-free-layout-2.md）:
#    PASSES、docs/trust-boundary.md の書き換えの行（長さの上限）、CHANGELOG.md の Unreleased（changelog.d/ に1変更1ファイル）
# 8. 全部を流して数え直す表（docs/coverage/spinel.md・bootstrap.md）を、ほかの変更と一緒に書き換えていない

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

# harness/*.rb の最初のコメント（1行目の決まり文句は除く）
def first_comment(path)
  File.foreach(path, encoding: "UTF-8").map(&:strip).find { _1.start_with?("# ") && !_1.start_with?("# frozen_string_literal:") }&.delete_prefix("# ")
end

harness_files = Dir[File.join(ROOT, "harness", "*.rb")].sort

if ARGV.include?("--harness")
  harness_files.each { |f| puts "#{File.basename(f).ljust(40)} #{first_comment(f)}" }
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

harness_files.each do |f|
  errors << "harness/#{File.basename(f)} に役割を書いたコメントがない（ファイルの役割は先頭のコメントに書く）" unless first_comment(f)
end

rewriter = rd("harness/source_rewrite.rb")
if (pair = unsorted(rewriter.scan(/^require_relative "(source_rewrite_\w+)"$/).flatten))
  errors << "harness/source_rewrite.rb の require_relative が名前の順でない（重複を含む）: #{pair.join(' / ')}。" \
            "読み込む順が要るときは、使う側のファイルに require_relative を書く"
end
passes = rewriter[/^  PASSES = \[\n(.*?)^  \]\.freeze$/m, 1]
if passes.nil? || passes.lines.any? { !_1.match?(/\A    \w+Pass,\s+# \S/) }
  errors << "harness/source_rewrite.rb の PASSES は、1行に1つの段と、その説明のコメントを書く"
end

# 1つの行に書き足していくと、並べて進めた変更が必ずぶつかる
REWRITE_ROW_LIMIT = 1_000
%w[docs/trust-boundary.md docs/trust-boundary.en.md].each do |rel|
  rd(rel).each_line.with_index(1) do |line, no|
    next unless line.include?("source_rewrite") && line.size > REWRITE_ROW_LIMIT

    errors << "#{rel}:#{no} の書き換えの説明が #{REWRITE_ROW_LIMIT} 字を超えた。書き換えごとの説明は足さず、docs/trust-boundary/changes/ に1ファイルで書く"
  end
end

if rd("CHANGELOG.md")[/^## Unreleased\n(.*?)(?=^## |\z)/m, 1]&.match?(/^(?:- |### )/)
  errors << "CHANGELOG.md の Unreleased に項目がある。changelog.d/ に1変更1ファイルで書く（changelog.d/README.md）"
end

# 数え直しの表は、main の上でまとめて作り直す変更だけが書き換える。origin/main がないところ（CI の浅い clone など）では調べない
RECOUNTED = %w[docs/coverage/spinel.md docs/coverage/bootstrap.md].freeze
RECOUNT_WITH = (RECOUNTED + %w[README.md README.ja.md]).freeze
base = IO.popen(["git", "-C", ROOT, "merge-base", "origin/main", "HEAD"], err: File::NULL, &:read).strip
unless base.empty?
  changed_since = ->(rev) { IO.popen(["git", "-C", ROOT, "diff", "--name-only", "-z", rev], &:read).split("\0") }
  changed = changed_since.(base)
  # main を取り込む途中では、main が変えた分も base との違いに出る。main と同じなら、この変更が書き換えたものではない
  recounted = changed & RECOUNTED & changed_since.("origin/main")
  if !recounted.empty? && !(changed - RECOUNT_WITH).empty?
    errors << "#{recounted.join('・')} をほかの変更と一緒に書き換えている。`git checkout origin/main -- #{recounted.join(' ')}` で戻し、" \
              "数は PR の説明に書く。表は main の上でまとめて作り直す（docs/decisions/2026-12-24-conflict-free-layout-2.md）"
  end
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

%w[check-diff check-static check-multi].each do |group|
  rows = rd("Makefile").scan(/^#{group}:(.*)$/).flatten.map(&:split)
  errors << "Makefile の #{group} の前提は1行に1つ" if rows.any? { _1.size != 1 }
  if (pair = unsorted(rows.flatten))
    errors << "Makefile の #{group} の前提が名前の順でない（重複を含む）: #{pair.join(' / ')}"
  end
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
  errors << "reports/ に下書きがある。Spinel への報告候補の下書きは非公開の Artifact「Spinel バグ報告の下書き」の reports/ に置く" \
            "（docs/decisions/2026-12-07-bug-reports-artifact.md）"
end

if errors.empty?
  puts "layout-check: ok (#{imports.size} imports, #{targets.size} targets, #{lean_files.size} modules)"
else
  warn errors.map { "layout-check: #{_1}" }
  exit 1
end
