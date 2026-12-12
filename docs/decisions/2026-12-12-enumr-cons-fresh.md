# Hash の each_with_object の Enumerator に each_cons を重ねる（2026-12-12）

## 背景

docs/decisions/2026-12-12-enumr-slice-fresh.md では `h.each_with_object(m).each_slice(k)` の仕様を書き、同じ順の `each_cons` を
残した。`each_cons` は受けた値を窓の配列にためて、`n` 個そろうたびに写しを渡す。`each_slice` と違って、ためた値は何回にもわたって
窓に残る。そのあいだに起きる書き換え（組み立てかけの窓の配列への `<<`、利用者のブロックによる memo への `<<`、中の Enumerator が
回しているあいだだけ書き換える Hash の番地）で、ためた値が指す配列（`[組の配列, m]` と組の配列）が崩れないことを言う必要がある。

`each_slice` では「組み立てかけの区切りの配列は、ためた値より前に作ったもの」で足りた。`each_cons` では、窓が `n` 個そろったあと、
毎回先頭を落とした写しを新しく作って `%r` にする。その写しはためた値より後ろにあるので、同じ言い方はできない。

## 決めたこと

意味論は変えていない。

- 窓を組み立てるブロックの1回ぶんの補題を `cons_blk_runEFHM`（`EnumrConsNextLemmas`）に強めた。組み立てかけの窓の配列を書き換えるのは
  窓がまだ `n` 個そろっていない回（`i < n`）だけで、そろったあとの回は新しく作った写しだけを書き換える。それを、書き換える番地の
  条件 `(i < n ∧ %r の番地)` と、`i < n` の回は `%r` が変わらないことで言う。利用者のブロックに渡す窓は `i + 1 - n` 番目（`hY` の
  前提に足した）。これまでの `cons_blk_runEFHN` はその系として残した
- `i < n` の回の窓の配列は呼び出しのはじめに作った配列なので、どの値よりも前にある。これで `each_slice` と同じく「値の関係
  `Rin i M` は `M` より前の番地だけの書き換えで崩れない」（`hstab`）だけで足りる
- `enumr_each_cons_stopsETXM`（`EnumrConsFreshLemmas`）: 中の Enumerator が `ChunkStopsETXM` の形で値を渡すとき、`each_cons(n)` の
  Enumerator の `%each_pack` は `ChunkStopsETX` の形で窓を `N + 1 - n` 個渡す。窓の関係は `heldConsR`（窓の配列の `t` 番目が中の
  `j + t` 番目の値の関係を満たす）
- `hash_ewo_cons_chunkStopsETX`: それを Hash の `each_with_object` の Enumerator に当てはめた形。`heldEwoC_at` で窓の `t` 番目の
  `[組の配列, memo]` と組の配列の中身を取り出す

仕様は tests/programs/hash_ewo_cons_memo.rb（`Specs/HashEwoConsMemo`）に書いた。tests/programs/hash_ewo_slice_memo.rb の4つのメソッドを
`each_cons` にしたもので、`j` 番目の窓の最初の組は `h` の `j` 番目の組になる。見つけた窓を返す `find` の値は `HashSliceMemoAt`
（`Specs/HashEwoSliceMemo`）をそのまま使う（長さは `k`、始まりは `i`）。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_ewo_cons_collect_until_call` | `m = []; h.each_with_object(m).each_cons(k).any? { \|s\| break nil if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > t }; m.size` | 足した数（`firstStopVal`） |
| `hash_ewo_cons_count_over_first_call` | `m = []; h.each_with_object(m).each_cons(k).count { \|s\| break -1 if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > s[0][1][0] }` | `breakCntVal`（最初の値が `h` の最初の値より大きい窓の数、負の窓があれば -1） |
| `hash_ewo_cons_collect_index_call` | `m = []; h.each_with_object(m).each_cons(k).find_index { \|s\| break nil if s[0][0][1] > t; s[0][1] << s[0][0][1]; s[0][0][1] == u }; m.size` | 足した数（`firstStopVal`） |
| `hash_ewo_cons_find_call` | `m = []; h.each_with_object(m).each_cons(k).find { \|s\| break nil if s[0][0][1] < 0; s[0][1] << s[0][0][1]; s[0][0][1] > t }` | nil か、見つけた窓（`HashSliceMemoAt`。`j` 番目は `[h の i + j 番目の組, memo]`） |

CRuby・Spinel・意味論の出力は一致した。

## 残したこと

- `each_with_index` の Enumerator に重ねる形（`h.each_with_index.each_slice(k)`・`each_cons(k)`）。固定した版の Spinel はこの呼び出しを
  受けつけないので、CRuby と意味論だけで比べることになる
- 窓の最初の組でなく、後ろの組（`s[1]` など）を読む仕様。`heldEwoC_at` は窓のどの位置でも取り出せるので、補題は足りている
