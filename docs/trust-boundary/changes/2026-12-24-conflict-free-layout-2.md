# 並行する変更がぶつかりにくい形にする（2回目）

docs/decisions/2026-12-24-conflict-free-layout-2.md

## 主張の変更

変えていない。Lean のファイルは変えていない。

## 信頼する基盤

増えも減りもしていない。`docs/trust-boundary.md` にあった `harness/source_rewrite.rb` の書き換えごとの説明を
[source-rewrite.md](../source-rewrite.md) に移した。書き換えの段の順・クラス・メソッドは変更の前と同じで、`harness/source_rewrite*.rb` の
変更は、`PASSES` の書き方と `require_relative` の置き方だけ。
