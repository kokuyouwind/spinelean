# Hash の each_slice・each_cons の内の each が受け手の Hash を読んで別の Hash に書く形（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-cons-lookup-hash.md では、外のブロックが回している最中の受け手の Hash `h` を `h[…]` で読み、
別の Hash `g` に書く形を示した（外の約束の `HashHas` で読める）。docs/decisions/2026-12-10-hash-slice-cons-inner-set.md では、
区切り・窓を `w.each { |kv| break if …; g[…] = … }` で回し、内のブロックの本体が `Hash#[]=` で書く形を示した（`elems_each_hset_untilN`）。
後者の次の候補の1つが、2つを組み合わせて、内の each のブロックが受け手の Hash 自身を読む形だった。

## 決めたこと

意味論は変えず、一般の補題も足さず、仕様の例を2つ足した。`elems_each_hset_untilN` は値の式 `ge` を任意の `RubyM Value` で受け、
`ge` が値を決める状態（内のブロックの各回の状態）だけを前提にしているので、受け手の Hash を読む式にもそのまま使えた。

- `tests/programs/hash_slice_cons_inner_lookup.rb` の `hash_slice_inner_lookup(h, k)`:
  `g = {}; h.each_slice(k) { |w| w.each { |kv| break if kv[1] < 0; g[kv[0]] = h[kv[1]] } }; g`。組の値で `h` を引くので、
  キーにない値なら既定値（nil）になる。仕様は、区切りごとに前から値が 0 以上で続く組のキーから `h[値]` への対応を前から書いたもの
  （`sliceLook`）。外は `hash_each_slice_stopsETH` に `W := (· = ga)`
- 同じファイルの `hash_cons_inner_lookup(h, k)`: `h.each_cons(k)` で、組の値から `h[値]` への対応を書く（`consLook`）。外は
  `hash_each_cons_stopsETH`
- 区切り・窓の1回分は `win_set_look`。`HashSliceConsInnerSet.win_set_kv` の、値の式が「`h` が番地 `ha` を指し、その Hash の組と既定値が
  `esH`・`dH` である状態」で値を決めればよい形。外の約束から受け取った `HashHas` を、`g` の番地だけを書き換える内のブロックの各回まで
  通す（`h` と `g` は別の番地なので `HeapUpd.hashGet_of_not`）
- `h[kv[1]]` は `h_get_kv1`。`Hash#[]` は回している最中（数が 0 でない）の Hash でも読めるので、数は問わない

キーが重ならない前提（`hnd`）は要らない（キーで引いた値を組の値と一致させる必要がない）。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 内の each が受け手の Hash に `Hash#[]=` で書こうとして例外になる形（回している最中のキーの追加）
- all?・none? の break の仕様の例、with_index・each_with_index の Enumerator への当てはめ
- 内の each の本体が受け手の Hash を読んだ値で `break` する形（条件の式も受け手を読む）
