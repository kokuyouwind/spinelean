# 同一性か凍結が見えうる文字列リテラル（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-string-literals.md](../../decisions/2026-12-25-string-literals.md)。

## 補題と定理

`lean/SpinelSem/StringLiteralLemmas.lean`:

- `str_lit_cruby`・`str_lit_spinel`: `%str_lit` は、CRuby モードでは書き換えできる新しい String、Spinel モードでは凍結した String を1つ作る
- `push_str_lit_cruby`: CRuby モードの `"s" << "t"` は `"st"`
- `push_str_lit_spinel`: Spinel モードの `"s" << "t"` は FrozenError で、リテラルを作ったほかに何も変えない

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。既にある補題に前提は足していない。

## 意味論の範囲

`nilConvO` に `%str_lit` の場合を1つ足した。読めるプログラムは、`harness/ast.rb` がこの呼び出しを出すようになるまで変わらない。

## 信頼する基盤

変わらない。`%str_lit` が CRuby と Spinel のリテラルを正しく写していることは、差分テストで確かめる。
