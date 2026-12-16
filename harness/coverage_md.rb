# frozen_string_literal: true

# docs/coverage/ の生成物（features.md・spinel.md・bootstrap.md）を読み直して、項目の並びにする。
# harness/coverage_artifact.rb（Artifact の JSON）と harness/site.rb（GitHub Pages の HTML）が使う。
# 読んだ項目を足し直した数が features.md の要約の表と合わないときは、Markdown の形が変わったとみなして止まる（check!）。

module CoverageMd
  module_function

  COV = File.expand_path("../docs/coverage", __dir__)

  STATUS = %w[済 一部 未 数えられず].push("Spinel で動かず").freeze
  # features.md の要約の表で ⚪ にまとめている状態
  GRAY = ["数えられず", "Spinel で動かず"].freeze

  # Markdown の表の1行を列に分ける（feature_coverage.rb の cell は | を \| にしている）
  def cells(line) = line.strip.delete_prefix("|").delete_suffix("|").split(/(?<!\\)\|/).map { _1.strip.gsub("\\|", "|") }

  def unquote(s) = s[/\A`(.*)`\z/, 1] || s

  def features(path)
    rows = []
    summary = {}
    section = group = nil
    File.foreach(path, chomp: true, encoding: "UTF-8") do |line|
      case line
      when /\A## (.+)\z/ then section = $1
                              group = nil
      when %r{\A<details><summary><b>(.+?)</b>} then group = $1
      when %r{\A</details>} then group = nil
      when /\A\| / then
        c = cells(line)
        next if c[0].empty? || c[0].start_with?("---") || %w[項目 メソッド].include?(c[0])

        if group
          status = c[1].sub(/\A\S+ /, "")
          raise "#{path}: 知らない状態 #{c[1]}（#{line}）" unless STATUS.include?(status)

          pass, total = c[2].split(" / ").map { Integer(_1) }
          example, reason = section == "文法要素" ? ["", c[3]] : (c[3].match(/\A`(.*?)` (.*)\z/)&.captures || ["", c[3]])
          rows << { "section" => section, "group" => group, "item" => section == "文法要素" ? c[0] : unquote(c[0]),
                    "status" => status, "pass" => pass, "total" => total, "example" => example, "reason" => reason }
        elsif section.nil?
          summary[c[0]] = c
        end
      end
    end
    [rows, summary]
  end

  # make coverage の生成物の最初の表（分類と件数）
  def corpus(path, group)
    File.read(path, encoding: "UTF-8").scan(/^\| (一致|不一致|仕様差|fuel 切れ|意味論の対象外|読めない|合計) \| (\d+) \|/).map do |k, n|
      { "section" => "テスト集", "group" => group, "item" => k, "status" => "", "pass" => n.to_i, "total" => 0, "example" => "", "reason" => "" }
    end
  end

  def pct(pass, total) = total.zero? ? "—" : format("%.1f%%", 100.0 * pass / total)

  # 読んだ項目から作り直した要約が features.md の要約の表と同じか
  def check!(rows, summary)
    raise "features.md の要約の表が読めない" if summary.empty?

    summary.each do |sec, c|
      rs = rows.select { _1["section"] == sec }
      pass = rs.sum { _1["pass"] }
      total = rs.sum { _1["total"] }
      count = ->(*st) { rs.count { st.include?(_1["status"]) }.to_s }
      got = [sec, pct(pass, total), c[2], count.("済"), count.("一部"), count.("未"), count.(*GRAY)]
      raise "features.md の #{sec} の要約が項目の合計と合わない: 表 #{c.inspect}・項目 #{got.inspect}" unless got == c
    end
  end

  # features.md の項目と、spinel.md・bootstrap.md の分類ごとの件数
  def load
    rows, summary = features(File.join(COV, "features.md"))
    check!(rows, summary)
    tests = corpus(File.join(COV, "spinel.md"), "Spinel のテスト") + corpus(File.join(COV, "bootstrap.md"), "CRuby の bootstraptest")
    raise "spinel.md・bootstrap.md の表が読めない" unless tests.size == 14

    [rows, summary, tests]
  end

  # 生成した Spinel と CRuby の版（features.md の2行目）
  def versions = File.read(File.join(COV, "features.md"), encoding: "UTF-8")[/Spinel: .*?CRuby: [^\s。]+/]
end
