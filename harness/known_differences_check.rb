# frozen_string_literal: true

# 前からある違いの一覧（harness/known_differences.tsv）が古くなっていないかを確かめる（make check の known-differences-check）。
#
#   $CRUBY harness/known_differences_check.rb
#
# 一覧の Spinel のテストだけを CRuby と意味論（CRuby モード）で動かす。もう違わないものと、なくなったものがあれば、一覧から外すように
# 知らせて失敗にする。いまは読めないもの（読めるようになったら違うとわかっているもの）は、残しておいてよい。
# 行の書き方（理由と担当が要る）は known_differences.rb が見る。

require_relative "runners"
require_relative "known_differences"
Encoding.default_external = Encoding::UTF_8

dir = ENV["SPINEL_TESTS"] || File.join(File.dirname(File.dirname(SPINEL)), "test")

# :different（まだ違う）、:unread（いまは読めない）か、一覧から外す理由
def state(path)
  return "テストがない" unless File.exist?(path)

  prog = SpinelAst.program(RequiredFiles.read(path), path)
  input = ProgramInput.beside(path)
  got = run_lean(JSON.generate(SpinelAst.with_input(prog, input), max_nesting: 0), "cruby", timeout: 60)
  got.agrees?(run_cruby(path, input:, timeout: 60)) ? "もう CRuby と違わない" : :different
rescue SpinelAst::Unsupported
  :unread
end

found = KnownDifferences.rows.to_h { |r| [r.test, state(File.join(dir, r.test))] }
old = found.filter_map { |test, why| "  #{test}: #{why}" if why.is_a?(String) }
abort ["known-differences-check: harness/known_differences.tsv から外してください", *old].join("\n") unless old.empty?
puts "known-differences-check: 一覧の #{found.size} 本のうち、まだ CRuby と違うもの #{found.values.count(:different)} 本、いまは読めないもの #{found.values.count(:unread)} 本"
