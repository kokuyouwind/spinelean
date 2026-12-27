# 配列でない値の join・値を2つ渡す Enumerator・モジュールの super（2026-12-28）

docs/decisions/2026-12-28-seeded-rewrites.md

## 信頼する基盤

- `harness/source_rewrite_implicit.rb` の `join` の書き換えは、受け手が配列のときだけ、中身を自作の `to_s` で文字列にする
- ToAryPass は、1回に2つ以上の値を渡しうる Enumerator があるファイルで、引数が2つ以上のブロックを書き換えない
- CaseEqPass も、同じようなファイルで `any?(p)` などをブロックに書き出さない。`p` が決まった値の配列なら書き換えない
- `harness/ast.rb` は、クラスが include したモジュールに同じ名前のメソッドがある `super` を、上のクラスの呼び出しとして読まない
