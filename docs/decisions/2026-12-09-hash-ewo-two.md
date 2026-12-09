# Hash の each_with_object の Enumerator を、値を2つ渡す Enumerator の count・uniq・select に当てはめる（2026-12-09）

## 背景

docs/decisions/2026-12-08-ewo-uniq-select.md で、配列・Range の `each_with_object(memo)`（ブロックなし）の Enumerator に
`enumr_count_two`・`enumr_uniq_two`・`enumr_select_stopsE` を当てはめた。Hash を受け手にした場合は見送っていた。Hash の繰り返し
（`%each_assoc`）は回しているあいだだけ Hash の番地（動いている `each` の数）を書き換えるので、`%each_pack` の約束は
`ChunkStopsET`（書き換えて戻す番地 `T` つき）になり、`ChunkStopsE` を受ける3つの補題にそのまま渡せなかった。

## 決めたこと

意味論は変えず、補題と仕様の例を足した。

### 値を2つ渡す Enumerator の count・uniq・select を `ChunkStopsET` を受ける形にする

- `enumr_count_twoT`（`EnumrTwoCountLemmas.lean`）・`enumr_uniq_twoT`（`EnumrTwoUniqLemmas.lean`）・`enumr_select_stopsET`
  （`SelectExcLemmas.lean`）: `%each_pack` が回しているあいだだけ番地 `T` を書き換えてよい形。不変条件 `J` は `T` の書き換えで、
  例外で抜けたときの性質 `Q` は長さを変えない `T` の書き換えで崩れないことを前提にする（`ChunkStopsET` と同じ）。ブロックに渡すときの
  ヒープの前提は `W0 ∨ T` の書き換えに広がる。`uniq`・`select` は `T` が呼び出しの前のヒープの中にあること（`hT`）も前提にする
  （作業用の Hash・結果の配列の番地と重ならないように）
- 元の `enumr_count_two`・`enumr_uniq_two`・`enumr_select_stopsE` は、`T` を空にした系として残した（`chunkStopsET_of_E`）。
  主張は変えていない
- `uniq` の1回の補題 `uniq_two_step` は、ヒープの比べる起点を受けたときのヒープの前半（`s.heap.take L`）に取り直して使う。
  `T` の番地の書き換えで「呼び出しの前のヒープから `W0` だけを書き換えた」が崩れるため。`HeapUpd.trans_ge`（2つ目の書き換えが
  起点より後ろの番地を書き換えてもよい `HeapUpd.trans`）を足した

### Hash の each_with_object の Enumerator（`HashEwoLemmas.lean`）

- `hash_each_with_object_enumr`: ブロックなしの `h.each_with_object(g)` が作る Enumerator
- `hash_ewo_pack_stopsET`: その `%each_pack` は Hash の `each_with_object(g)`（Enumerable の本体の `each` を `%each_assoc` にしたもの）
  に、受けた2つの値を組の配列にまとめて `yield` するブロックを渡す。`i` 回目に渡すのは新しい配列 `[組の配列, g]` で、組の配列も
  直前に作った新しい配列 `[k, v]`（`hashEwoR`）。`each_assoc_stops` の当てはめで、`ChunkStopsET`（`T` は Hash の番地）

### 仕様の例（`tests/programs/hash_ewo_two.rb`・`Specs/HashEwoTwo.lean`）

- `hash_ewo_count_call`: `h.each_with_object(k).count { |kv, m| kv[1] > m }` は値が `k` より大きい組の数
- `hash_ewo_uniq_call`: `h.each_with_object(k).uniq { |kv, m| kv[0] > m }.size` はキーが `k` より大きいかどうかで分けた種類の数
- `hash_ewo_select_call`: `h.each_with_object(k).select { |kv, m| kv[1] > m }` は組 `[[k, v], memo]` の配列の番地を集めた新しい配列で、
  中身は順に値が `k` より大きい組

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- Hash の `each_with_object` の Enumerator のほかの値を2つ渡す Enumerator のメソッド（`map`・`any?` など。`enumr_map_stopsE_two`・
  `enumr_pred_two` の `ChunkStopsET` 版）
- docs/decisions/2026-12-08-hash-slice-cons-direct.md の残り: 内の `break` が値を持つ形、`pairs_each_add_upto` の条件を一般の述語にした形
