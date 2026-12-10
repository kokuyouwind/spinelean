# Hash の each_slice・each_cons の外のブロックが受け手の Hash を読んで別の Hash に書く形（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-cons-set-hash.md で、外のブロックが `Hash#[]=` で別の Hash `g` に書く形を示した。
次の候補の1つが、外のブロックが回している最中の受け手の Hash 自身を読み、別の Hash に書く形（`g[キー] = h[キー]`）だった。

## 決めたこと

意味論は変えず、新しい一般の補題も足さずに、仕様の例を2つと、その系を足した。

- `tests/programs/hash_slice_cons_lookup_hash.rb` の `hash_slice_lookup_hash(h, k)`:
  `g = {}; h.each_slice(k) { |w| g[w[0][0]] = h[w[-1][0]] }; g`。外は `hash_each_slice_stopsETH` で、区切りを渡すときに
  受け手の Hash の組と既定値が変わっていないこと（`HashHas`）を受け取る。ブロックが書き換えてよい番地は `g` の Hash だけ
  （`W := (· = ga)`）。受け手の Hash のキーが重ならなければ、`h[区切りの最後の組のキー]` はその組の値
  （`HashSliceConsLookupPush.assocR_kv`）。仕様は、区切りごとの `hashInsert` を前から重ねたもの（`sliceFirstLast`）
- 同じファイルの `hash_cons_lookup_hash(h, k)`: `h.each_cons(k) { |w| g[w[-1][0]] = h[w[0][0]] }`。外は `hash_each_cons_stopsETH`。
  仕様は `consLastFirst`（窓の最後の組のキーから最初の組の値への対応）
- `w[-1]` は区切り・窓の最後の組で、一般の補題 `arrIndex_neg_one`（空でない配列の `-1` 番目は最後の要素）で読む
- 系 `*_call_list`: 受け手の Hash のキーは重ならないので、区切りの最初のキー・窓の最後のキーもどれも違う（`kf_inj`）。
  `hashInsert` は毎回末尾に足すだけで、`g` の組は対応を順に並べたもの（`HashSliceConsSetHash.foldl_hashInsert_fresh`）。
  前の例の系 `*_call_fresh` と違い、キーが違うことを前提に足さず、前提のキーが重ならないこと（`hnd`）から出す

足し算をしないので、整数のモードに収まる前提は要らない。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 内の each の本体が `Hash#[]=` で書く形（`elems_each_push_untilN` の Hash 版）
- each_slice・each_cons の Enumerator の any?・uniq の仕様の例
- 外のブロックが受け手の Hash に `Hash#[]=` で書こうとして例外になる形（回している最中のキーの追加）
