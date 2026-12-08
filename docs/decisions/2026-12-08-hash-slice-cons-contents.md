# Hash の each_slice・each_cons の区切り・窓の中身（組）を使う仕様（2026-12-08）

## 背景

docs/decisions/2026-12-08-hash-slice-cons-wi-rev.md で、Hash から直接作った `each_slice(k)`・`each_cons(k)` の Enumerator の
`with_index(o).reverse_each` が、区切り・窓を後ろから渡すこと（`hash_slice_wi_reverse_each_stopsE`・`hash_cons_wi_reverse_each_stopsE`）
を示した。渡す区切り・窓の中身は `assocSliceR`・`assocConsR`（`t` 番目は Hash の組を写した配列 `[k, v]`）で言っていたが、仕様の例は
区切り・窓の長さしか使っておらず、組そのものを読む形と、利用者のブロックがヒープを書き換える形（`W` が空でない）の例がなかった。

## 決めたこと

意味論は変えず、補題と仕様の例を足した。

### 区切り・窓の組を読む補題（`lean/SpinelSem/HashSliceConsContentsLemmas.lean`）

- `assocSliceR_at`・`assocConsR_at`: 区切り・窓の配列の `t` 番目（`arrIndex`）は、`es` の `j * n + t` 番目（窓は `j + t` 番目）の
  組を中身に持つ配列。利用者のブロックの `s[t][0]`・`s[t][1]` をそのまま評価できる形
- `arrIndex_pair_zero`・`arrIndex_pair_one`: 組の配列 `[k, v]` の 0 番目と 1 番目
- `tailSum f S c`: 後ろから `c` 個の和 `f (S - c) + … + f (S - 1)`。`reverse_each` で後ろから足した和のモデル

### 仕様の例（`tests/programs/hash_slice_cons_contents.rb`・`Specs/HashSliceConsContents.lean`）

- `hash_slice_first_vals_call`: `h.each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; t += s[0][1] }`
  （`rescue IndexError` で囲む）は、位置が `m` 以上の区切りの最初の組の値 `vf (j * k)` の和（`tailSum`）を返す
- `hash_cons_first_keys_call`: `h.each_cons(k).with_index(1).reverse_each { |w, i| break if i < m; t += w[0][0] }` は、
  位置が `m` 以上の窓の最初の組のキー `kf j` の和を返す
- `hash_cons_vals_into_call`: `e = h.each_cons(k).with_index(1); r = []; e.reverse_each { |w, i| break if i < m; r << w[0][1] }` は、
  後ろの窓から順に最初の組の値を並べた配列を返す。利用者のブロックが Enumerator より後ろに作った配列 `r` を書き換える
  （`W := (· = r の番地)`）。補題の `W` の条件（呼び出しの前のヒープより後ろで、`reverse_each` を呼ぶときのヒープの長さより前）を
  満たすよう、`r` は Enumerator を作ったあとに作る

キーや値が整数であることは、`es` の各組について `es[j].1 = .int (kf j)`・`es[j].2 = .int (vf j)` の前提で言う。和が整数のモードに
収まることは前提（Spinel モードの `Integer` の上限）。

## Spinel との差

`with_index` に続く `reverse_each` は固定版の Spinel がコンパイル時に断る（`# spinel-refuses:` の印）。CRuby と意味論は一致する。

## 次の候補

- 区切り・窓の全部の組を読む仕様（ブロックの中で `s.each { |kv| ... }` と回す。入れ子のブロックの不変条件が要る）
- Hash を受け手にした `each_slice`・`each_cons` を `with_index` なしで直接ブロックつきで呼ぶ形（`hash_each_slice_stopsET` を
  `ChunkStopsE` の形に落とした仕様の例）
