# frozen_string_literal: true

# reports/*.md（Spinel への報告候補の下書き）の先頭に書く束と優先度を読む（check_reports.rb と upstream_check.rb が使う）。
# 1件1行の表を reports/README.md に持たないのは、並べて足す変更がぶつかるため（docs/decisions/2026-12-06-conflict-free-layout.md）。
module ReportMeta
  LINE = /^> 束: (T\d+)・優先度: ([SABC])\s*$/

  # 下書きの名前 => { bundle:, priority:, title: }。束の行がない下書きは bundle が nil
  def self.load(root)
    Dir[File.join(root, "reports", "*.md")].sort.filter_map do |f|
      name = File.basename(f, ".md")
      next if name == "README"

      src = File.read(f, encoding: "UTF-8")
      head = src.split(/^---$/, 2).first
      m = head.match(LINE)
      title = src[/^# (?:下書き: )?(.+)$/, 1]
      [name, { bundle: m && m[1], priority: m && m[2], title: }]
    end.to_h
  end
end
