# 区切りの配列をブロックが書き換える `each_slice`（2026-12-13）

## 背景

docs/decisions/2026-12-12-enumr-slice-fresh.md の `enumr_each_slice_stopsETXM`（中の Enumerator が回すたびに新しい配列を渡す
Enumerator の `each_slice(n) { ... }`）は、利用者のブロックが書き換えてよい番地 `W` を呼び出しより前の番地に限っていた（前提
`hWt : ∀ j, W j → j < h.length`）。このため、ブロックが渡された区切りの配列（`s << x`・`s[0] = x`）や、その中の値の配列
（`s[0][0][1] = x`）を書き換える形は書けなかった。docs/decisions/2026-12-12-hash-ewi-slice-cons.md と
docs/decisions/2026-12-13-arr-ewi-slice-cons.md の「残したこと」にあった項目。

## 決めたこと

意味論は変えていない。

- `each_slice` の本体は、区切りが満ちた回だけ利用者のブロックを呼び、そのとき組み立てかけの区切りの配列（`%r`）をそのまま渡して、
  そのあと新しい配列に取り替える。それまでにためた値はみなその区切りに入っていて、次の区切りの値はブロックのあとで作る。
  だからブロックが呼び出しより後ろの番地を書き換えても、前にためた値には届かない
- 区切りが満ちなかった回は利用者のブロックを呼ばないので、ヒープで書き換えるのは組み立てかけの区切りの配列だけ。これを
  `slice_blk_runEQH`・`slice_blk_stepEQH` の結論に足した（強める変更）。`enumr_each_slice_stopsETXM` はこれで前にためた値が崩れないことを
  言い、前提 `hWt` を外した（強める変更）。それを使う `hash_ewo_slice_chunkStopsETX`・`hash_ewi_slice_chunkStopsETX`・
  `arr_ewi_slice_chunkStopsETX`・`range_ewi_slice_chunkStopsETX` からも `hWt` を外し、呼んでいる仕様を直した
- 利用者は `W` に「呼び出しより後ろの番地」を入れて、ブロックが区切りの配列や、その中の `[組の配列, memo]`・組の配列を書き換える
  ことを言える。最後のヒープの関係は `heapUpd_tail_iff` で呼び出しより前の番地の話に戻せる
- 仕様は tests/programs/hash_ewo_slice_mutate.rb（`Specs/HashEwoSliceMutate`）に書いた。`h.each_with_object([])` の Enumerator に
  `each_slice(k)` を重ねた形は Spinel も受けつけるので、CRuby・Spinel・意味論で比べられる（3者一致）

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `hash_ewo_slice_last_any_call` | `h.each_with_object([]).each_slice(k).any? { \|s\| break nil if s[0][0][1] < 0; s[0] = s.last; s[0][0][1] > t }` | `breakPredVal`（区切りの最後の組の値が `t` より大きい区切り、最初の組の値が負の区切りが先なら nil） |
| `hash_ewo_slice_double_count_call` | `h.each_with_object([]).each_slice(k).count { \|s\| s[0][0][1] = s[0][0][1] * 2; s[0][0][1] > t }` | 最初の組の値の2倍が `t` より大きい区切りの数。Hash は元のまま（書き換えたのは組の写し） |
| `hash_ewo_slice_key_index_call` | `h.each_with_object([]).each_slice(k).find_index { \|s\| break nil if s[0][0][1] > t; s[0][0][0] = s[0][0][1]; s[0][0][0] == u }` | `breakIdxVal`（最初の組の値が `u` の区切り） |
| `hash_ewo_slice_dup_find_call` | `h.each_with_object([]).each_slice(k).find { \|s\| break nil if s[0][0][1] < 0; s << s[0]; s[0][0][1] > t }` | nil か、末尾に先頭をもう1つ足したあとの区切り（`HashSliceDupAt`） |

区切りの配列と、その中の配列が同じ番地でないことは、`heldEwo_not_pair`（区切りの中の値はどれも呼び出しより後ろの
`[組の配列, memo]` を指すので、区切りの配列の中身が `[a, 整数]` や `[a, memo]` になることはない）で言う。

## `each_cons` を外した理由

`each_cons` は窓の値を何回にもわたって持ち越す。窓の配列は毎回の写しだが、中の値の配列（`[組の配列, memo]` や `[x, 番号]`）は
続く窓と同じものを指す（CRuby も同じ）。ブロックがそれを書き換えると次の窓の値が変わるので、「前に受けた値の配列は崩れない」
（`heldConsR`）という今の約束のままでは言えない。書き換えてよい番地を「渡した窓の配列だけ」に絞るには、回ごとに変わる番地の
集合を約束に入れる必要がある（`ChunkStopsETX` の `W` は呼び出しのあいだ同じ）。今回は `each_slice` だけにした。

## 残したこと

- `each_cons` の窓の配列をブロックが書き換える形（回ごとに書き換えてよい番地が変わる約束が要る）
- 配列・Range の `each_with_index.each_slice(k)` で区切りを書き換える仕様（補題は今回の一般化で使える。Spinel は断るので
  CRuby と意味論だけで比べる）
