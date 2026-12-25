# frozen_string_literal: true

# 前からある、意味論と CRuby の違いの一覧（harness/known_differences.tsv。docs/decisions/2026-12-25-stopped-output.md）。
# 一覧にあるテストは、coverage.rb と changed_programs.rb が「知っている違い」として分けて示し、失敗にはしない。
# 直ったものが残らないように、known_differences_check.rb が確かめる。
module KnownDifferences
  FILE = File.join(__dir__, "known_differences.tsv")
  CAUSES = %w[意味論 読む側].freeze
  Row = Struct.new(:test, :cause, :reason, :owner, keyword_init: true)

  module_function

  def rows
    @rows ||= parse(File.read(FILE, encoding: "UTF-8"))
  end

  # 理由と担当のない行で、新しい誤りを隠せないようにする
  def parse(text)
    found = text.lines(chomp: true).reject { _1.empty? || _1.start_with?("#") }.map do |line|
      cells = line.split("\t", -1).map(&:strip)
      raise ArgumentError, "known_differences.tsv: テスト・原因・理由・担当の4つの欄が要る: #{line}" unless cells.size == 4 && cells.none?(&:empty?)
      raise ArgumentError, "known_differences.tsv: 原因は #{CAUSES.join("か")}: #{line}" unless CAUSES.include?(cells[1])

      Row.new(**Row.members.zip(cells).to_h)
    end
    names = found.map(&:test)
    raise ArgumentError, "known_differences.tsv: 名前の順に、1つずつ書く" unless names == names.sort.uniq

    found
  end

  # path（か、テストの名前）の行。なければ nil
  def [](path) = rows.find { _1.test == File.basename(path) }
end
