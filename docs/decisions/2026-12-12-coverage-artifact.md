# 2026-12-12 対応状況の一覧を Artifact にも載せ続ける

## 背景

対応状況の一覧は、はじめ非公開の Artifact「spinelean の対応状況一覧」で作り、のちに `docs/coverage/features.md`（`make coverage-features`）に移した
（docs/decisions/2026-12-11-feature-coverage.md）。Artifact は移したあと更新されず、数が古いままだった。
ユーザーは、グラフと絞り込みのある Artifact のほうが見やすいので、両方を新しく保ちたいと依頼した。

## 決めたこと

- `harness/coverage_artifact.rb`（`make coverage-artifact`）が、`docs/coverage/` の features.md・spinel.md・bootstrap.md から、
  Artifact が読む JSON（`{rows, meta}`）を `build/coverage-artifact/coverage.json` に作る。試し書きは動かさない
- 新しいデータの生成物（features.json など）は足さず、すでにコミットしている Markdown を読み直す。並行するスレッドがぶつかる
  生成物を増やさないため。読み直した項目の合計が features.md の要約の表と合わないときは、Markdown の形が変わったとみなして止まる
- Artifact に載せるのは、PR をマージしたあとの main の作業コピーから（`make lean-snapshot-publish` と同じ時点）。
  並行する2本のスレッドがそれぞれのブランチの数を載せると、main にない数が出てしまうため
- 定期実行は作らない。数が変わるのは対応を広げるスレッドがマージしたときだけなので、そのスレッドが載せれば足りる
- リポジトリには Artifact の URL を書かない（layout-check が claude.ai へのリンクを拒む）。Artifact は題名で探し、URL はプロジェクトのメモリに置く

## 限界

- Artifact に載せる手順（JSON のアップロードとデータセットの書き換え）は Artifact の tool が要るので、スクリプトではなくスレッドが行う。
  スレッドが手順を飛ばすと Artifact は古いままになる。いつの数かは Artifact のソースの「入力」（docs/coverage を最後に変えたコミット）でわかる
