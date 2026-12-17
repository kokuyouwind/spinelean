# frozen_string_literal: true

# GitHub Pages に置く HTML（対応状況の一覧と、文法・意味論のリファレンス）を build/site/ に作る（make site。
# docs/decisions/2026-12-16-github-pages.md・2026-12-17-pages-reference.md）。
#
#   $CRUBY harness/site.rb          # build/site/ に書く
#
# 入力はリポジトリの中だけ:
# - docs/coverage/ の生成物（harness/coverage_md.rb が読み直す。make coverage-features・make coverage が書く）
# - site/syntax.yml・site/semantics.yml と Lean のソース・harness/ast.rb（文法と構成子のリファレンス。harness/site_reference.rb）
# - site/ の ERB のひな形と CSS（意味論の読み物の規則は site/semantics.{en,ja}.html.erb に手で書いたもの）
# 試し書きも Lean のビルドも動かさないので数秒で終わる。

require "cgi"
require "erb"
require "fileutils"
require_relative "coverage_md"
require_relative "site_reference"

module Site
  module_function

  ROOT = File.expand_path("..", __dir__)
  SRC = File.join(ROOT, "site")
  OUT = File.join(ROOT, "build", "site")
  REPO = "https://github.com/kokuyouwind/spinelean"

  def h(s) = CGI.escapeHTML(s.to_s)

  def src_link(rel, line = nil) = "#{REPO}/blob/main/#{rel}#{"#L#{line}" if line}"

  # 1行の Markdown 風の文（`code` だけ）を HTML にする
  def inline(s) = h(s).gsub(/`([^`]+)`/) { "<code>#{$1}</code>" }

  # ---- 対応状況（docs/coverage/） ----

  STATUS_CLASS = { "済" => "ok", "一部" => "part", "未" => "no", "数えられず" => "na", "Spinel で動かず" => "na" }.freeze

  def pct(pass, total) = total.zero? ? nil : 100.0 * pass / total

  # 割合の棒（数えた試し書きがなければ —）
  def meter(p)
    return '<span class="meter empty"><span></span></span> <span class="pctn">—</span>' if p.nil?

    %(<span class="meter"><span style="width:#{format("%.1f", p)}%"></span></span> <span class="pctn">#{format("%.1f", p)}%</span>)
  end

  def anchor(section, group) = "#{section == "文法要素" ? "f" : "c"}-#{group.ascii_only? ? group : group.unpack1("H*")}"

  # features.md の要約の表と同じ割合（一致した試し書き ÷ 試した数。⚪ は入れない）
  def summarize(rows)
    pass = rows.sum { _1["pass"] }
    total = rows.sum { _1["total"] }
    count = ->(*st) { rows.count { st.include?(_1["status"]) } }
    { pct: pct(pass, total), ok: count.("済"), part: count.("一部"), no: count.("未"), na: count.(*CoverageMd::GRAY) }
  end

  def coverage
    rows, _summary, tests = CoverageMd.load
    sections = rows.group_by { _1["section"] }.transform_values do |rs|
      rs.group_by { _1["group"] }.map { |g, grs| [g, summarize(grs), grs] }
    end
    corpus = tests.group_by { _1["group"] }.transform_values { |ts| ts.to_h { [_1["item"], _1["pass"]] } }
    { sections:, totals: sections.transform_values { |gs| summarize(gs.flat_map(&:last)) }, corpus:,
      versions: CoverageMd.versions, commit: `git -C #{ROOT} log -1 --format='%h %cs' -- docs/coverage`.strip }
  end

  # ---- 言語 ----

  # 英語をサイトの根に、日本語を ja/ に置く。英語の見出し・項目名は site/i18n.en.tsv（日本語<TAB>英語）
  LANGS = { "en" => "", "ja" => "ja/" }.freeze

  def dict
    @dict ||= File.readlines(File.join(SRC, "i18n.en.tsv"), chomp: true, encoding: "UTF-8")
                  .reject { _1.empty? || _1.start_with?("#") }.to_h { _1.split("\t", 2) }
  end

  # 対応状況の見出し・項目名・状態などを言語に合わせる。ASCII だけの名前（メソッド名・クラス名）はそのまま
  def tr(lang, s)
    return s if lang == "ja" || s.ascii_only?

    dict.fetch(s) { raise "site/i18n.en.tsv に「#{s}」の英語がない（足してから make site）" }
  end

  # ---- 書き出し ----

  def template(name, lang)
    path = [File.join(SRC, "#{name}.#{lang}.html.erb"), File.join(SRC, "#{name}.html.erb")].find { File.exist?(_1) }
    ERB.new(File.read(path, encoding: "UTF-8"), trim_mode: "-")
  end

  # ページの中に埋めるひな形（言語ごとの名前があればそちら）
  def partial(name, lang, **locals)
    template(name, lang).result_with_hash(locals.merge(site: self, lang:, t: ->(s) { tr(lang, s) }))
  end

  def render(name, lang, title:, **locals)
    root = "../" * LANGS.fetch(lang).count("/")
    other = LANGS.keys.find { _1 != lang }
    vars = { site: self, lang:, root:, t: ->(s) { tr(lang, s) } }
    body = template(name, lang).result_with_hash(locals.merge(vars))
    template("layout", lang).result_with_hash(vars.merge(title:, body:, page: name, other:,
                                                         other_href: "#{root}#{LANGS.fetch(other)}#{name}.html"))
  end

  def build
    FileUtils.rm_rf(OUT)
    cov = coverage
    SiteRef.check!
    ref = SiteRef
    titles = { "en" => %w[Coverage Syntax Semantics], "ja" => %w[対応状況 文法 意味論] }
    written = LANGS.flat_map do |lang, dir|
      FileUtils.mkdir_p(File.join(OUT, dir))
      cov_t, syn_t, sem_t = titles.fetch(lang)
      { "index" => render("index", lang, title: "spinelean", cov:),
        "coverage" => render("coverage", lang, title: "#{cov_t} — spinelean", cov:),
        "syntax" => render("syntax", lang, title: "#{syn_t} — spinelean", ref:),
        "semantics" => render("semantics", lang, title: "#{sem_t} — spinelean", ref:) }.map do |n, html|
        File.write(File.join(OUT, dir, "#{n}.html"), html)
        "#{dir}#{n}.html"
      end
    end
    FileUtils.cp(File.join(SRC, "style.css"), OUT)
    File.write(File.join(OUT, ".nojekyll"), "")
    puts "#{OUT.delete_prefix("#{ROOT}/")}/ に #{written.join("・")} を書きました"
  end
end

Site.build if $PROGRAM_NAME == __FILE__
