# ArySet の要素を整数以外に広げる（2026-12-15）

docs/decisions/2026-12-15-ary-set.md の続き。Spinel の `packages/set/set.rb` を写した `ArySet` の仕様は、要素を整数に
限っていた。実際の Set は文字列やシンボルを入れることが多いので、要素の種類を広げた。

## 要素にできる値

`Specs/ArySet.lean` の `Key`: Integer・String（中身が ASCII）・Symbol・nil・true・false。1つの集合に混ぜてよい。
どれも `eql?` が値の等しさになる（`eql_dispatch`）。`ArySet` の `find_member`・`remove_member` は `e.eql?(x)` で比べるので、
所属の判定と取り除く要素が値の等しさで決まる。

入れなかったもの:

- Float: NaN は自分と `eql?` でない（`Float#eql?` は C の `==`）。値の等しさにならない
- 配列・Hash・ユーザーのクラスのオブジェクト: `eql?` が中身やユーザーのメソッドで決まる
- ASCII でない String: 意味論の String のメソッドが対象外にする

## 意味論に足したもの

Symbol・nil・true・false の `eql?` が意味論になかった（`:a.eql?(:a)` が意味論の対象外）。CRuby 4.0.4 ではどれも
`Kernel#eql?`（`rb_obj_equal`、同一性）で、即値なので値の等しさになる。`===` と同じ式で足した
（`symSendMore`・`nilSendMore`・`boolSendMore`）。CRuby・Spinel と一致することは `tests/programs/ary_set.rb` で確かめた。

## 主張の変わり方

`include_call`・`add_call`・`delete_call`・`merge_call`・`union_spec` などの主張の `List Int` を `List Key` に、`ints` を
`keys` に変えた。整数だけの場合は `ints_eq_keys`（`ints xs = keys (xs.map Key.int)`）で前の主張に戻るので、一般化にあたる。
