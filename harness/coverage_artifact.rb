# frozen_string_literal: true

# docs/coverage/ の生成物（features.md・spinel.md・bootstrap.md）から、Artifact「spinelean の対応状況一覧」が読む
# JSON（{rows, meta}）を作る（docs/decisions/2026-12-12-coverage-artifact.md）。
#
#   $CRUBY harness/coverage_artifact.rb   # make coverage-artifact。build/coverage-artifact/coverage.json に書く
#
# 試し書きは動かさない。make coverage-features・make coverage が書いた Markdown を読み直すだけなので数秒で終わる。
# 読んだ項目を足し直した数が features.md の要約の表と合わないときは、Markdown の形が変わったとみなして止まる。
#
# Artifact に載せる手順（Artifact の tool が要るので、このスクリプトではなくスレッドが行う）:
#   1. Artifact の tool の upload_asset で coverage.json を足し、返った url（/_blob/...）を控える
#   2. db_write で datasets/coverage を update する: source.url をその url に、description を下の「入力」と同じ内容に、
#      updated を {at: いまの時刻（ISO・Z つき）, by: "Claude"} にする（ifVersion は db_get で読んだもの）
#   3. db_get で data/users/me/check と runs を読み、ページが動いているかを見る

require "fileutils"
require "json"
require_relative "coverage_md"

ROOT = File.expand_path("..", __dir__)
OUT = File.join(ROOT, "build", "coverage-artifact", "coverage.json")
rows, summary, tests = CoverageMd.load

versions = CoverageMd.versions
commit = `git -C #{ROOT} log -1 --format='%h %cs' -- docs/coverage`.strip
input = "spinelean の docs/coverage/（最後に変えたコミット #{commit}）。#{versions}。" \
        "メソッドの一覧は Spinel の src/builtin_arity.inc、文法要素は Spinel の README の Supported Ruby Features"
meta = [
  { "label" => "coverage_artifact.rb", "value" => File.read(__FILE__, encoding: "UTF-8"), "type" => "code", "lang" => "ruby" },
  { "label" => "入力", "value" => input },
]
File.write(OUT.tap { FileUtils.mkdir_p(File.dirname(_1)) }, JSON.generate({ "rows" => rows + tests, "meta" => meta }))
puts "#{OUT.delete_prefix("#{ROOT}/")} を書きました（#{rows.size} 項目・#{summary.keys.join("・")}）"
puts "入力: #{input}"
