# 自作の `join` を持つ Array の下のクラス（2026-12-27）

決定の記録: docs/decisions/2026-12-27-array-subclass-join.md

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

変わらない。

## 信頼する基盤

`harness/source_rewrite_operators.rb` の `to_s` の段は、Array か、Array を継承したクラスか、モジュールが `join` を定義していて、
`join` の呼び出しがあるファイルを書き換えない。書き換える形が減るだけで、増えるものはない。
