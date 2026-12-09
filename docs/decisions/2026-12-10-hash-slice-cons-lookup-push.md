# Hash の each_slice・each_cons の区切り・窓の中の each が、回している最中の受け手の Hash を読む形（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-cons-break-push.md で、Hash の `each_slice`・`each_cons` の区切り・窓を
`w.each { |kv| break kv[1] if kv[1] < 0; r << kv[0] }` で回し、外の配列に積む形を示した。次の候補として、内のブロックが受け手の
Hash 自身を読む形（`h[kv[0]]` など）を挙げていた。

Hash の `each_slice`・`each_cons` の約束（`ChunkStopsETX`・`ChunkStopsET`）は、回しているあいだだけ Hash の番地 `a` を書き換えてよい
（`T`。動いている `each` の数を1つ増やす）と言う。ブロックに値を渡すときのヒープについては「呼び出しの前のヒープから `W` と `T` の番地を
書き換えたもの」としか言わないので、ブロックは Hash の番地の中身を何も知らず、`h[k]` を読めなかった。

## 決めたこと

意味論は変えず、補題の約束を強めた。

- `HashHas H a es d`: 番地 `a` が、組の列 `es`・既定値 `d` の Hash であること（動いている `each` の数は問わない）
- `hash_each_slice_stopsETXH`・`hash_each_cons_stopsETXH`: `hash_each_slice_stopsETX`・`hash_each_cons_stopsETX` の証明をそのまま使い、
  渡す値の関係を `assocSliceR`・`assocConsR` と `HashHas` の組にした形。回しているあいだは数が `m + 1`、`each_slice` の最後の
  （`n` 個に満たない）区切りは数を戻してから渡すので数は `m` で、どちらも `HashHas` になる
- `chunkStopsETX_mono_R`（TmpWriteProtocol.lean）: 渡す値の関係を弱める。これで元の `hash_each_slice_stopsETX`・`hash_each_cons_stopsETX` は
  主張を変えずに系になる
- `hash_each_slice_stopsETH`・`hash_each_cons_stopsETH`: `break`・例外のあとの性質を使わない形（`B`・`X` が偽）

仕様の例は `tests/programs/hash_slice_cons_lookup_push.rb` の2つ。

- `hash_slice_lookup_push(h, k)`:
  `r = []; h.each_slice(k) { |w| x = w.each { |kv| break kv[0] if h[kv[0]] < 0; r << h[kv[0]] }; r << x if x.is_a?(Integer) }; r`
- `hash_cons_lookup_push(h, k)`: `each_cons(k)` で、内は同じ

内のブロックは、外の配列 `r` に積んだあとのヒープで `h[kv[0]]` を引く。`r` の配列は Hash と別の番地なので、`HashHas` は崩れない。
キーが重ならない（`(es.map Prod.fst).Nodup`）とき、`j` 番目のキーで引くと `j` 番目の値（`lookup_nodup`）。仕様は、区切り・窓ごとに、
前から値が 0 以上で続く組の値と、次の組があればそのキーを積んだ列をつないだものが `r` の中身になること。

キーが重ならない前提は、Ruby の Hash では常に成り立つが、意味論の `.hash` オブジェクトの型には入っていないので、前提として書いた。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 外のブロックの書き換えを `Hash#[]=` などにした形（別の Hash に書く。受け手の Hash に書くと、回している最中のキーの追加で例外になる）
- `HashHas` を Hash の `each`・`each_with_index` など、ほかの `T` つきの約束にも足す
