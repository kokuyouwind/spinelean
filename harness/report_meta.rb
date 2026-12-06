# frozen_string_literal: true

# Spinel への報告候補の下書き（reports/*.md）の先頭に書く束と優先度を読む（check_reports.rb と upstream_check.rb が使う）。
# 1件1行の表を reports/README.md に持たないのは、並べて足す変更がぶつかるため（docs/decisions/2026-12-06-conflict-free-layout.md）。
#
# 下書きは matz/spinel に出すまで公開しないので、spinelean ではなく private リポジトリ spinel-bug-reports の reports/ に置く
# （docs/decisions/2026-12-07-bug-reports-repo.md）。そのリポジトリを手元に clone し、環境変数 SPINEL_BUG_REPORTS にその場所を入れる。
# tests/programs の `# spinel-bug: reports/X.md` や harness/fuzz.rb の `report:` は、そのリポジトリの中のパスを指す。
module ReportMeta
  ENV_NAME = "SPINEL_BUG_REPORTS"

  # spinel-bug-reports を clone した場所。環境変数がなければ nil
  def self.root
    dir = ENV[ENV_NAME]
    dir && !dir.empty? ? File.expand_path(dir) : nil
  end

  # 下書きを置いたディレクトリ。環境変数がないか、そこに reports/ がなければ例外
  def self.dir!
    r = root or raise "#{ENV_NAME} が未設定（private リポジトリ spinel-bug-reports を clone した場所を入れる）"
    d = File.join(r, "reports")
    File.directory?(d) or raise "#{ENV_NAME}=#{r} に reports/ がない"
    d
  end

  LINE = /^> 束: (T\d+)・優先度: ([SABC])\s*$/

  # 下書きの名前 => { bundle:, priority:, title: }。束の行がない下書きは bundle が nil
  def self.load(dir = dir!)
    Dir[File.join(dir, "*.md")].sort.filter_map do |f|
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
