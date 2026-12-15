# Enumerator::Lazy と min_by(n)・max_by(n)

docs/decisions/2026-12-15-enumerator-lazy.md

## 補題と定理

LazyLemmas.lean: `builtinEnumTarget_arrLazyE`・`builtinEnumTarget_arrLazyY`・`builtinEnumTarget_arrByNToA`（内部の配列のメソッドが
組み込みの Enumerable の表で引けること）と `arr_lazy_enumr`（`[xs, nil, nil].%lazy_e` は、xs が配列なら、ヒープの末尾にその内部の
配列の `%lazy_y` を覚えた Enumerator を作る）。

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない。

## 意味論の範囲

Enumerable の本体の `min_by(n)`・`max_by(n)`（キーがどれも違う Integer か String のとき。`enumByNE`）と、ブロックなしの `min_by`・
`max_by` の Enumerator（`enumrWrapNames`・`enumrKinds` の最後に `min_by`・`max_by`・`%lazy_y` を足した）。内部の配列のメソッド
`%lazy_e`・`%lazy_y`・`%by_n_to_a`（Array の表の最後。`lazyMethods`）。テストプログラム tests/programs/enumerator_lazy.rb・
enumerator_lazy_find.rb・enumerator_lazy_spinel_bugs.rb・min_by_count.rb・min_by_count_spinel_bugs.rb。

## 信頼する基盤

`harness/ast.rb`: `x.lazy` から始まる段の並びを、その場で回す呼び出しのレシーバのときだけ `[前の段, :段の名前, 引数].%lazy_e` に読む
（`LAZY_BLOCK_OPS`・`LAZY_ARG_OPS`・`LAZY_PLAIN_OPS`・`LAZY_FORCE`・`lazy_stage?`・`lazy_stage_call`・`lazy_force_check`。段の
ブロックは Proc にし、`proc_call?` で外のローカル変数をとらえる）。`force` を `to_a` に読む。`x.min_by(n).to_a`・`x.max_by(n).to_a` を
`[x, n, nil].%by_n_to_a`（`max_by` は `[x, n, :max_by]`） に読む（`by_n_to_a?`・`by_n_to_a_call`）。
