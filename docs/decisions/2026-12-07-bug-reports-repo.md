# Spinel への報告候補の下書きを private リポジトリに移す

2026-12-07。ユーザーの判断（OSS 公開に向けた整理。docs/decisions/2026-12-06-oss-cleanup.md）。

## 決めたこと

- `reports/` にあった Spinel への報告候補の下書きを、private リポジトリ `kokuyouwind/spinel-bug-reports` の `reports/` に移す。
  spinelean からは消す
- 理由: 下書きは matz/spinel に出す前のもので、公開リポジトリに置くと本体の人が知る前に外で読まれる。
  別のプロジェクト（Spinel を直す作業）からも参照するので、spinelean の外の private リポジトリにする
- 移した先でもディレクトリは `reports/` のままにする。`tests/programs` の `# spinel-bug: reports/X.md`、`harness/fuzz.rb` の
  `report: "reports/X.md"`、コメントの `reports/X.md` は、そのリポジトリの中のパスを指す（書き換えずに済み、並行する変更ともぶつからない）
- 下書きを読む道具（`harness/check_reports.rb`・`harness/upstream_check.rb`・`harness/report_meta.rb`）は spinelean に残す。
  tests/programs と fuzz.rb の参照との照合が spinelean 側にあるため。下書きの場所は環境変数 `SPINEL_BUG_REPORTS`
  （spinel-bug-reports を clone した場所）で渡す
- `make check` の `reports-check` は、`SPINEL_BUG_REPORTS` が未設定なら飛ばしたことを出して成功で終わる（下書きを持たない人も
  `make check` を流せるように）。`make upstream-check` は未設定なら止まる
- `layout-check` は spinelean に `reports/` のファイルがあれば落ちる（移したあとに下書きが戻ってこないように）

## 環境

クラウド環境と定期実行の upstream-check では、spinel-bug-reports を clone して `SPINEL_BUG_REPORTS` を設定する必要がある。
設定しないと reports-check は飛ばされ、upstream-check は下書きを調べられない。
