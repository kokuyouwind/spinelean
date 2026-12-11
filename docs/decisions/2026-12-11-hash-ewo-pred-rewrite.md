# all?・none? のブロックが受け手の Hash の既にあるキーの値を書き換える形（2026-12-11）

## 背景

docs/decisions/2026-12-11-hash-ewo-pred-inner-add.md は、Hash の `each_with_object(memo)`（ブロックなし）の Enumerator の `all?`・
`none?` のブロックが、受け手の Hash にまだないキーを足そうとして RuntimeError になる形を示し、次の候補に「memo がすでにキーのとき」を
残していた。既にあるキーへの代入は回している最中でもよく（値だけを書き換える）、`%each_assoc` は組をその都度読むので、まだ読んで
いない組の書き換えた値があとでブロックに渡る。

これまでの約束 `ChunkStopsETX` では、この形を言えなかった。呼ぶ側の不変条件 `J` は、回しているあいだだけ書き換える番地 `T`（Hash の
番地）のどんな書き換えでも崩れてはいけないので、`J` は Hash の組を言えない。`hash_ewo_pack_stopsETXI` はブロックが Hash の番地を
書き換えない（`¬ W a`）ことを前提にしている。

## 決めたこと

意味論は変えていない。約束を1つ足し、それを使う補題を足して、仕様の例 `tests/programs/hash_ewo_pred_rewrite.rb` を足した。

- `ChunkStopsETXS`（TmpWriteShapeProtocol）: `ChunkStopsETX` に2つのヒープの関係を足した約束。`TR` は `J`・`Q` が崩れなくてよい `T` の
  書き換えを絞る関係（Hash なら、組と既定値はそのままで数だけ変わる `HashCntOnly`）。`SR` はブロックが成功して進むとき（`B`・`X` なら
  `break`・例外のときも）と呼び出し全体が保つ関係（Hash なら、組の数・既定値・動いている `each` の数が変わらない `HashShape`）。
  `SR`・`TR` が自明なら `ChunkStopsETX` から従う（`chunkStopsETXS_of_ETX`）
- `enumr_pred_twoTXBS`（EnumrTwoPredLemmas）: `enumr_pred_twoTXB` を `ChunkStopsETXS` に広げた形。証明は元のものに `SR`・`TR` を
  通しただけで、`enumr_pred_twoTXB` は同じ主張の系として残した
- `hash_ewo_pack_stopsETXS`（HashEwoMutLemmas）: ブロックが Hash の番地を書き換えてよい（`W a`）`%each_pack`。値は、渡すときの Hash の
  `i` 番目の組（`hashEwoRM`）。組をその都度読む繰り返し `each_assoc_dyn` を足した（`each_assoc_mut` は読む組の列を前もって決める形）
- `all_rewrite(h, t)`: `h.each_with_object(t).all? { |kv, m| h[m] = 0 if kv[1] < 0; kv[1] <= m }`。前提はキー `t` があること。
  `i` 番目に読む値は、それより前に負の値を読んだか（`rwFlag`）で決まる `rdV`。値は読む値が `t` より大きい組がなければ true
  （`rwVal`）、Hash は読み終えたところまでに負の値を読んでいればキー `t` の値が 0 になり、動いている `each` の数は 0 に戻る
  （`all_rewrite_call`）
- `none_rewrite(h, t)`: `all?` を `none?` に、`kv[1] <= m` を `kv[1] > m` にした形（`none_rewrite_call`）

`ChunkStopsETX` の定義そのものを広げることも考えたが、これを使う補題が多いので、新しい約束を足して、使う側（`enumr_pred_twoTXB`）だけを
一般化した。

## Spinel との差

Spinel は Hash の `each_with_object(memo)` の Enumerator の `all?`・`none?` で、回す前の値のまま判定する（`h.each`・ブロックつきの
`h.each_with_object`・Enumerator の `each` は書き換えた値を読む）。下書き reports/2026-12-11-hash-ewo-enumr-pred-stale-values.md（T10）。
CRuby と意味論は一致する。

## 次の候補

- `hash_ewo_pack_stopsETXS` を `any?`・`find`・`count`・`find_index` に当てはめる（`ChunkStopsETXS` 版の `enumr_*` が要る）
- Hash の `each_slice`・`each_cons` の Enumerator の `all?`・`none?` で値を書き換える形
- `enumr_find_index_twoTXB` を Hash の `each_with_index`・`each_with_object` の Enumerator に当てはめる
