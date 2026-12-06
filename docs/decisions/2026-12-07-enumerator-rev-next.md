# 段階128: Enumerator を受け手にした reverse_each の一般の仕様と next の証明（2026-12-07）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階127 の次の候補のうち、推奨順の先頭の
「Enumerator を受け手にした `reverse_each` の `next` の一般の補題」を選んだ。意味論は変えていない。凍結した主張も変えていない。

## `reverse_each` の一般の仕様（`EnumrRevNextLemmas.lean`）

段階124 で意味論に入れた `n.times.reverse_each.next` などは、差分テストで確かめただけで証明はなかった。
Enumerator の `reverse_each` の本体（Enumerable の `reverse_each` の `each` を `%each_pack` にした形）は次のとおり動く。

1. `%each_pack` で受け手の値を新しい配列 `%r` に集める（`to_a` と同じ）
2. `%j` を `%r` の長さにし、`%j` が 0 より大きいあいだ、`%j` を 1 減らして `%r[%j]` を `yield` する
3. self を返す

証明は `each_slice`・`each_cons`（段階126・127）と同じ組み立てにした。

- 集める段の不変条件: `i` 個を受けたあと、`%r` の配列（呼び出しの後で作った番地 `q0`）の中身は `ys.take i`
- 渡す段: 段階115 の `whileLoop_count_err` で、`i` 回まわったあと `%j = ys.length - i`。`i` 番目に渡す値は
  `ys[ys.length - 1 - i] = ys.reverse[i]`
- `enumr_reverse_each_stopsW`: 受け手の Enumerator の `%each_pack` が値の列 `ys` を順に渡して終わるなら、`reverse_each` は
  `ys.reverse` を順に渡して終わる。利用者のブロックは `break` で抜けてよい
- `enumr_rev_enumr_packStopsW`: その Enumerator の `%each_pack` も `ys.reverse` を順に渡す
- `enumr_reverse_each_enumr`: ブロックなしの `e.reverse_each` が作る Enumerator
- `times_rev_next`・`times_rev_next_end`: `n.times.reverse_each` の `next` は `i` 番目に `n - 1 - i` を返し、最後まで回ったら
  StopIteration

`each_cons` と同じく、集めた配列 `%r` は `yield` のあとも読み続けるので、利用者のブロックが `%r` を書き換えないことが要る。
`enumr_reverse_each_stopsW` には「呼び出しの後に作った番地はブロックが書き換えない」前提 `hWt` を置いた。利用者のブロックには
`%r` の要素しか渡らず、`%r` そのものには Ruby のプログラムから届かない。`next` の証明では `W` は空なので、この前提はいつも成り立つ。

`%j` を長さから 1 ずつ減らすので、Spinel のモードでは長さが Integer に収まること（`ys.length < 2^63 - 1`）を前提にした
（配列の `reverse_each` の `arr_reverse_each_stopsE` と同じ）。

`%next_ok` が nil になることは、段階127 の `chain_nextOkNil` が `reverse_each` も扱っていたので、そのまま使った。

## 仕様（`tests/programs/enumerator_rev_next_spec.rb`・`Specs/EnumeratorRevNextSpec.lean`）

- `rev_count_call`: `n.times.reverse_each` を `loop` と `next` で最後まで回した回数は `n.toNat`
- `first_rev_call`: `0 < n` なら `n.times.reverse_each.next` は `n - 1`

CRuby・Spinel・意味論の出力は一致する。

## 対象にしなかったもの

- 回数が `2^970` を越える Float の `step`
- `reverse_each` の Enumerator を包んだ Enumerator の `next`（`n.times.reverse_each.each_slice(2)` など。一般の補題を重ねれば届く）
