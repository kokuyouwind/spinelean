# frozen_string_literal: true

# Spinel への報告候補の下書き（reports/*.md）の先頭に書く束と優先度を読む（check_reports.rb と upstream_check.rb が使う）。
# 1件1行の表を reports/README.md に持たないのは、並べて足す変更がぶつかるため（docs/decisions/2026-12-06-conflict-free-layout.md）。
#
# 下書きは matz/spinel に出すまで公開しないので、spinelean ではなく非公開の Artifact「Spinel バグ報告の下書き」の reports/ に置く
# （docs/decisions/2026-12-07-bug-reports-artifact.md）。その reports/ を手元に写し、写した場所（reports/ の親）を環境変数 SPINEL_BUG_REPORTS に入れる。
# tests/programs の `# spinel-bug: reports/X.md` や harness/fuzz.rb の `report:` は、その Artifact の中のパスを指す。
module ReportMeta
  ENV_NAME = "SPINEL_BUG_REPORTS"

  # 下書きの写しの場所（reports/ の親）。環境変数がなければ nil
  def self.root
    dir = ENV[ENV_NAME]
    dir && !dir.empty? ? File.expand_path(dir) : nil
  end

  # 下書きを置いたディレクトリ。環境変数がないか、そこに reports/ がなければ例外
  def self.dir!
    r = root or raise "#{ENV_NAME} が未設定（非公開の Artifact「Spinel バグ報告の下書き」の reports/ を写した場所を入れる）"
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
