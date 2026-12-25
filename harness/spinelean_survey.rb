# frozen_string_literal: true

# ふつうに書いた Ruby のプログラム（tests/spinelean_survey/*.rb）を bin/spinelean check に通し、
# どれだけそのまま spinelean で通るかと、通らない理由の多い順を出す（docs/decisions/2026-12-01-balas-hints.md）。
# 機能を足したら流し直して、詰まりどころが減ったかを見る。make check には入れない（通らないのが前提のプログラムなので）
#
#   $CRUBY harness/spinelean_survey.rb [DIR]

require "open3"
Encoding.default_external = Encoding::UTF_8
require_relative "spinelean_hints"

ROOT = File.expand_path("..", __dir__)
dir = ARGV[0] || File.join(ROOT, "tests", "spinelean_survey")
files = Dir[File.join(dir, "*.rb")].sort
abort "#{dir} に *.rb がありません" if files.empty?

tally = Hash.new { |h, k| h[k] = [] }
passed = 0
files.each do |f|
  name = File.basename(f)
  out, status = Open3.capture2e(RbConfig.ruby, File.join(ROOT, "bin", "spinelean"), "check", f)
  out = out.force_encoding(Encoding::UTF_8)
  src = RequiredFiles.read(f)
  probs = SpinelAst.problems(src, f)
  reasons =
    if !probs.empty?
      probs.map { SpineleanHints.explain(_1)[0] }
    elsif out.include?("は spinelean の Ruby の外です")
      out.lines.grep(/行目: /).map { _1.sub(/\A\s*\d+ 行目: /, "").strip.sub(/クラス \S+ の/, "クラスの") }
    elsif out =~ /意味論の対象外: ([^（\n]*)/
      ["意味論の対象外: #{$1}"]
    else
      []
    end
  ok = status.success? && reasons.empty?
  passed += 1 if ok
  reasons.uniq.each { tally[_1] << name }
  puts format("%-20s %s", name, ok ? "通る" : reasons.uniq.join(" / "))
end

puts
puts "そのまま通る: #{passed} / #{files.size}"
puts "通らない理由（含むファイルの数の多い順）:"
tally.sort_by { |k, v| [-v.size, k] }.each do |reason, names|
  puts format("  %2d  %s（%s）", names.size, reason, names.join(", "))
end
