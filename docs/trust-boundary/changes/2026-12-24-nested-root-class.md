# モジュールの中の `class ::C` を、トップレベルに出す（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-nested-root-class.md](../../decisions/2026-12-24-nested-root-class.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。モジュールの中に `class ::Integer`・`class ::C` を書く形が読めるようになった。
`class Thread; class Mutex` のように、組み込みのモジュールの中の組み込みのクラスを開く形は読まなくなった。前は違う値になっていた。

## 信頼する基盤

`harness/source_rewrite_namespaces.rb` が、入れ子の `class ::C` の行き先と、組み込みのモジュールが持つ定数を見るようになった。
組み込みのモジュールの定数は、書き換えを動かしている CRuby に問い合わせる。
