# 意味論の `unpack` が持たない書式と値を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-unpack-directives.md](../../decisions/2026-12-25-unpack-directives.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。決定の記録の書式と値が、読む前の書き換えで動くようになった。

## 信頼する基盤

`harness/library_sources/pack.rb` の `__sr_unpack_all` と、`harness/source_rewrite_pack.rb` の、意味論の unpack と足した関数のどちらを使うかの
判断。検査は `make pack-check`。
