# 段階101: Array#first(n)・last(n) の一般の補題と、受け手に新しいキーを足すブロックの Hash#group_by（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階100 の「次にやること」から選んだ。意味論は変えていない。
凍結した主張も変えていない。

## `Array#first(n)`・`last(n)`

段階100 で意味論に入れた `aryFirstLastN`（CRuby 4.0.4 の `ary_take_first_or_last_n` の写し）の一般の補題を
`lean/SpinelSem/ArrayFirstLastLemmas.lean` に置いた。

- `arr_first_n_run`・`arr_last_n_run`（と `dispatch_*` の形）: `0 <= n`（long に収まる）なら、先頭・末尾の `n` 個の新しい配列。
  末尾の `n` 個は `lastN xs n = xs.drop (xs.length - n)` と書く
- `arr_first_neg_run`・`arr_last_neg_run`: 負の `n` は ArgumentError「negative array size」で、状態は変えない
- 結果の列の性質: `lastN_length`・`lastN_eq_reverse`（逆順の先頭）・`lastN_of_le`・`lastN_getElem?`・`take_append_lastN`
  （`first(n)` と `last(len - n)` をつなぐと元の列）

`lean/SpinelSem/Specs/ArrayFirstLast.lean`（`tests/programs/array_first_last.rb`）: `split_at(xs, n)`（`[xs.first(n), xs.last(xs.size - n)]`）
と `ends(xs, k)` の仕様。`split_at` の2つの配列をつなぐと元の配列になることも示した。

## 受け手に新しいキーを足すブロックの `Hash#group_by`

段階98 の一般の仕様 `hash_group_by_blk_end` の「ブロックが例外を起こす」側を、具体的なプログラムに当てはめた
（`lean/SpinelSem/Specs/GroupRaise.lean`、`tests/programs/group_raise.rb`）。`hash_group_raise(h)`
（`h.group_by { |k, v| h[k + 100] = v; v }`）は1回目のブロックで RuntimeError になり、`group_by` も同じ例外で止まり、Hash は
元のまま（組も `each` の数も同じ）。ブロックの1回は段階92 の `UniqReceiverMut.raise_blk_step` をそのまま使った。

## Spinel との違い

`array_first_last.rb` は CRuby・Spinel・意味論で一致する。`group_raise.rb` は Spinel が足そうとしたキーを残す既知のバグ
（`reports/2026-12-02-hash-each-add-key-kept.md`、束 T10）に当たるので `# spinel-bug:` 注釈をつけた。新しい下書きはない。

## 残したもの

- `1..2.5` の `last(n)`（`to_a.last(n)`。Float の終わりの Range の `to_a` の一般の補題がまだない）
