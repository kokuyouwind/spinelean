# 書き換えが足す関数の名前の重なり（2026-12-30）

決定の記録は [docs/decisions/2026-12-30-ivar-row-name.md](../../decisions/2026-12-30-ivar-row-name.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

- `source_rewrite_value_ivars.rb`: 値のインスタンス変数を引く関数の名前を `__sr_slot` から `__sr_ivar_row` に変えた。Struct と Data の代わりの
  クラスのメソッドと重ならない。信頼する内容は変わらない
- `harness/library_sources/sockets.rb`: 先読みがあるときの IOError の文を、待たない受け取りでは「recvfrom for buffered IO」にした
