# Hash から直接作った each_slice・each_cons の with_index(o).reverse_each（2026-12-08）

## 背景

`h.each_slice(k)`・`h.each_cons(k)`（ブロックなし）は、Hash とメソッドの名前と `k` を覚えた Enumerator になる。その `%each_pack` は
Hash の `each_slice`・`each_cons` を呼び、どちらも Enumerable の本体で、区切りや窓を組み立てるブロックを Hash の `%each_assoc` に渡す。

- `%each_assoc` は組ごとに新しい配列 `[k, v]` をヒープの末尾に作って渡すので、区切りや窓に入る値の列が前もって決まらない
- 区切り・窓を組み立てるブロックの補題（`slice_blk_runEQ`・`cons_blk_runEF`）は、値の列 `ys` が前もって決まっている形で、
  利用者のブロックに渡すときのヒープが、前に受けた値の配列を書き換えていないことを言えなかった
- `%each_assoc` は回しているあいだだけ Hash の「動いている `each` の数」を書き換える（docs/decisions/2026-12-08-hash-tmp-write.md の `T`）

## 決めたこと

意味論は変えず、区切り・窓のブロックの補題を、ヒープの関係を受け渡す形に広げた。

### ヒープの関係を受け渡す形（旧形は系）

- `slice_blk_runEQH`（`EnumrSliceNextLemmas.lean`）・`cons_blk_runEFH`（`EnumrConsNextLemmas.lean`）: 利用者のブロックに渡すときの
  ヒープは、受けたときのヒープから組み立てかけの配列（ローカル変数の `%r`）とヒープの末尾だけを書き換えたもの、という前提を `hY` に
  足した（呼ぶ側が使える情報が増える）。区切りでは、渡すのが満ちた区切りであること（`j * n + n ≤ i + 1`）も足した。結論のヒープの
  関係は、利用者のブロックが書き換える番地 `Wu` と、`%r`・ヒープの末尾に分けて言う。`slice_blk_runEQ`・`cons_blk_runEF` は主張を
  変えずにその系にした
- 呼ぶ側（Hash の `each_slice`）は、受けた値の列 `zs` を不変条件の中で存在で持ち、新しい形の補題を `ys := zs ++ [v]` で使う。
  受けた組の配列の番地と中身は `AssocTrack` で追う

### Hash の `each_slice`・`each_cons`（`lean/SpinelSem/HashSliceConsWiRevLemmas.lean`）

- `assocSliceR`・`assocConsR`: `j` 番目の区切り・窓は番地 `L0` 以上の配列で、長さが決まっていて、`t` 番目は組の配列（`assocR`）
- `hash_each_slice_stopsET`・`hash_each_cons_stopsET`: `h.each_slice(n) { ... }`・`h.each_cons(n) { ... }` は `ChunkStopsET W (· = a)`
  （`a` は Hash の番地）。最後の満ちていない区切りは、Hash を戻したあとに渡す
- `hash_each_slice_enumr`・`hash_each_cons_enumr`・`hash_*_pack_unfold`: Enumerator を作ることと、その `%each_pack` の展開
- `chunkStopsET_layer`（`TmpWriteProtocol.lean`）: `chunkStopsE_layer` の `T` つきの形。`hash_*_enumr_chunkStopsET` はこれで作る
- `hash_slice_wi_reverse_each_stopsE`・`hash_cons_wi_reverse_each_stopsE`: `with_index(o).reverse_each { ... }`（`wi_reverse_each_stopsELRT`）

仕様の例: `tests/programs/hash_slice_cons_wi_rev.rb`・`Specs/HashSliceConsWiRev.lean` の `hash_slice_wi_rev_call`（例外で抜ける）と
`hash_cons_wi_rev_call`（`break` で抜ける）。値は区切り・窓の長さの和で、組の数だけで決まる。

## Spinel との差

`with_index` に続く `reverse_each` は固定版の Spinel がコンパイル時に断る（`# spinel-refuses:` の印）。CRuby と意味論は一致する。

## 次の候補

- 区切り・窓の中身（組そのもの）を使う仕様（`assocSliceR` の各要素の `assocR` から、キーや値の和を言う）
- 状態を変える利用者のブロック（`W` が空でない）での Hash の `each_slice`・`each_cons`
