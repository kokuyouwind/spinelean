# Spinel への報告候補の下書きを非公開の Artifact に移す

2026-12-07。ユーザーの判断（OSS 公開に向けた整理。docs/decisions/2026-12-06-oss-cleanup.md）。

## 決めたこと

- `reports/` にあった Spinel への報告候補の下書きを、非公開の Artifact「Spinel バグ報告の下書き」に1件1ファイル
  （`reports/<名前>.md`）で移す。spinelean からは消す
- 理由: 下書きは matz/spinel に出す前のもので、公開リポジトリに置くと本体の人が知る前に外で読まれる。
  別のプロジェクト（Spinel を直す作業）からも読む。private リポジトリも考えたが、直すたびにコミットが要るので、
  ファイルを直接直せて版が残る Artifact にした
- 置き場所の中でもディレクトリは `reports/` のままにする。`tests/programs` の `# spinel-bug: reports/X.md`、`harness/fuzz.rb` の
  `report: "reports/X.md"`、コメントの `reports/X.md` は、その Artifact の中のパスを指す（書き換えずに済み、並行する変更ともぶつからない）
- Artifact には一覧ページ（`index.html`、束と優先度で絞り込める）と、その目次 `manifest.json`（下書きの先頭の
  `> 束: Tn・優先度: X` から作る）も置く
- 下書きを読む道具（`harness/check_reports.rb`・`harness/upstream_check.rb`・`harness/report_meta.rb`）は spinelean に残す。
  tests/programs と fuzz.rb の参照との照合が spinelean 側にあるため。Artifact の `reports/` を手元に写し、
  写した場所（`reports/` の親）を環境変数 `SPINEL_BUG_REPORTS` で渡す
- `make check` の `reports-check` は、`SPINEL_BUG_REPORTS` が未設定なら飛ばしたことを出して成功で終わる（下書きを持たない人も
  `make check` を流せるように）。`make upstream-check` は未設定なら止まる
- `layout-check` は spinelean に `reports/` のファイルがあれば落ちる（移したあとに下書きが戻ってこないように）

## 運用

- 新しい下書きは Artifact に足し、`manifest.json` を作り直す。spinelean の PR には入れない
- 定期実行の upstream-check と、reports-check を流したいスレッドは、先に Artifact の `reports/` を手元に写して
  `SPINEL_BUG_REPORTS` を設定する
