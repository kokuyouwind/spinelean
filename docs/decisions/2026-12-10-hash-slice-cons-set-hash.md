# Hash の each_slice・each_cons の外のブロックが Hash#[]= で別の Hash に書く形（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-cons-break-push.md などで、Hash の `each_slice`・`each_cons` を直接ブロックつきで呼び、
外のブロックが別の配列に `<<` で積む形を示した。次の候補として、外のブロックが `<<` 以外の書き換え（`Hash#[]=` など）で
別のオブジェクトに書く形を何段階も挙げていた。

## 決めたこと

意味論は変えず、新しい一般の補題も足さずに、仕様の例を2つと、その系を足した。

- `tests/programs/hash_slice_cons_set_hash.rb` の `hash_slice_heads(h, k)`:
  `g = {}; h.each_slice(k) { |w| g[w[0][0]] = w.length }; g`。外は `hash_each_slice_stopsET`（`ChunkStopsET`）で、
  ブロックが書き換えてよい番地を `g` の Hash だけにする（`W := (· = ga)`）。回しているあいだ一時的に書き換わる番地 `T` は
  受け手の Hash の番地で、`g` とは別なので、外の不変条件（`g` の組）は崩れない
- 同じファイルの `hash_cons_tails(h, k)`: `h.each_cons(k) { |w| g[w[0][0]] = w[-1][1] }`。外は `hash_each_cons_stopsET`。
  `w[-1]` は窓の最後の組（`arrIndex` の負の添字）
- `g[キー] = 値` は `hash_set`（`each` の外の Hash なので数が 0）で、組を `hashInsert` で書き換える。仕様は、区切り・窓ごとの
  `hashInsert` を前から重ねたもの（`sliceHeads`・`consTails`）が `g` の組になること。同じキーが2回来れば後の値で、
  `Hash#[]=` と同じ
- 系 `*_call_fresh`: 区切り・窓の最初の組のキーがどれも違えば、`hashInsert` は毎回末尾に足すだけで、`g` の組は対応を順に並べた
  ものになる（`foldl_hashInsert_fresh`）

足し算をしないので、整数のモードに収まる前提は要らない。`w.length` は Integer なので Spinel モードでも収まる。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 外のブロックが受け手の Hash 自身を読み、別の Hash に書く形（`g[kv[0]] = h[kv[0]]` など）
- 内の each の本体が `Hash#[]=` で書く形（`elems_each_push_untilN` の Hash 版）
- each_slice・each_cons の Enumerator の any?・uniq の仕様の例
