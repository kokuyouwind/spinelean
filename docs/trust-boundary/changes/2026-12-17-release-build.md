# ビルド済みの意味論を GitHub Release から配る

docs/decisions/2026-12-17-release-build.md

## 主張の変更

変えていない。

## 信頼する基盤

spinelean 自身の検査（`make check`）は変わらない。外のプロジェクトがリリースした版に依存するときは、タグの push で
`.github/workflows/release-build.yml` がビルドした `SpinelSem` の `.olean` と `spinel-sem` を Lake が落として使い、意味論と補題を
そのプロジェクトのカーネルでは確かめ直さない。プロジェクトの定理は手元のカーネルが確かめる。`lake build --no-cache` なら
ソースからビルドしてすべて確かめる。docs/trust-boundary.md の「信頼する基盤」に1行足した。
