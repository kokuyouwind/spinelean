# Hash の each_slice・each_cons の内の each が受け手の Hash に新しいキーを足そうとして例外になる形（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-cons-inner-lookup.md では、内の each のブロックが回している最中の受け手の Hash `h` を読んで、
別の Hash に書く形を示した。その次の候補の1つが、内の each のブロックが受け手の Hash 自身に `Hash#[]=` で新しいキーを足そうとして
RuntimeError（can't add a new key into hash during iteration）になる形だった。Ruby で Hash を回しながら書き換えるときに実際に起きる
例外で、意味論は `hashSendCore` の `[]=` で、動いている `each` の数が 0 でない Hash にないキーを足すと `hashIterAddError` にしている。

これを証明するには、区切り・窓を受け取ったブロックが「いま Hash が回っている最中（数が 0 でない）」ことを知る必要がある。これまでの
外の約束（`hash_each_slice_stopsETXH`・`hash_each_cons_stopsETXH`）は、渡すときの Hash の組と既定値（`HashHas`）だけを渡し、数は
存在で隠していた。

## 決めたこと

- `HashIterAt H a es d busy`: 番地 `a` の Hash の組と既定値が `es`・`d` で、`busy` なら数が 0 でない
- `hash_each_slice_stopsETXI`: 渡すときの関係を `assocSliceR ∧ HashIterAt H a es d (j < es.length / n)` にした形。満ちた区切りは
  Hash の `each` の中で渡すので数が 0 でない。満ちていない最後の区切りは、`each` が終わって数を戻してから渡す（CRuby の
  `enum_each_slice` も `rb_block_call` の後で残りを渡す）。`hash_each_slice_stopsETXH` は主張を変えずにその系にした（`chunkStopsETX_mono_R`）
- `hash_each_cons_stopsETXI`: 同じく `assocConsR ∧ HashIterAt H a es d True`。窓はどれも `each` の中で渡す。`*_stopsETXH` はその系
- 仕様の例 `tests/programs/hash_slice_cons_inner_add.rb`:
  `added = true; begin; h.each_slice(k) { |w| w.each { |kv| break if kv[1] < 0; h[:last] = kv[0] } }; rescue RuntimeError; added = false; end; h[:last] = 0; added`
  （`each_cons` 版は `h[:last] = kv[1]`）。内の each は最初の組で必ず止まる（値が負なら `break`、そうでなければ例外）ので、
  区切り・窓の1回分は `win_first_add`（`each_arr_stops` の当てはめ。`hash_set_busy` で例外）。結果は「どれかの区切り・窓の最初の
  組の値が 0 以上なら false」（`headNonneg`）で、どちらでも Hash は `:last` に 0 を足したもの（例外で抜けても数が戻っている。
  `ChunkStopsETX` の `X`）
- `each_slice` 版の定理は「満ちていない最後の区切りがあれば、その最初の組の値が負」を前提にした。その区切りでは数が戻っているので
  足すと例外にならずにキーが足されるが、外の約束はブロックが受け手の Hash を書き換えないことを求めるため。テストプログラムでは
  その場合（`hash_slice_inner_add({ 1 => 2 }, 3)` が true）も CRuby・意味論で一致することを確かめた

## Spinel との差

Spinel は `each_slice`・`each_cons` のブロックの中でも新しいキーを足して例外にしない。`Hash#map`・`sum` で同じことが起きる既存の
下書き（T10、`hash-map-add-key`）と同じ原因とみて、テストに `# spinel-bug:` で付け、下書きに `each_slice`・`each_cons` も同じと書き足した。

## 次の候補

- 満ちていない最後の区切りで受け手の Hash に書く形（外の約束に「数を戻したあとの最後の区切りでは受け手を書いてよい」を足す）
- 既にあるキーを書き換える形（例外にならず、まだ渡していない組の値が変わる。外の約束が組の列を固定しているので広げ方の設計が要る）
- all?・none? を break で抜ける例と with_index への当てはめ、break の条件式も受け手を読む形
