# Hash の each_slice・each_cons を直接ブロックつきで呼び、内の each が break で抜けてよい仕様（2026-12-08）

## 背景

docs/decisions/2026-12-08-hash-slice-cons-each.md で、Hash から作った `each_slice(k)`・`each_cons(k)` の Enumerator の
`with_index(1).reverse_each` のブロックの中で、区切り・窓を `each` で回して組を全部読む仕様を示した（`pairs_each_add`）。
次の候補として次の2つを挙げていた。

- 内のブロックが `break` で抜ける形（`s.each { |kv| break if …; … }`。内の `break` は内の `each` だけを抜ける）
- Hash の `each_slice`・`each_cons` を `with_index` を挟まず直接ブロックつきで呼ぶ形

## 決めたこと

意味論は変えず、補題と仕様の例を足した。

### 内の `break` の補題（`lean/SpinelSem/HashSliceConsDirectLemmas.lean`）

- `pairs_each_add_upto`: 組の配列 `ps` を `ps.each { |kv| break if kv[bsel] > m; t += kv[sel] }` で回すと、`kv[bsel]` が `m` を
  超える最初の組（`u0` 番目）の手前までの `sel` 番目を足す。`each_arr_stops` の当てはめで、内の不変条件は `pairs_each_add` と同じ
  「`u` 個足したあとの環境 `sumEnv`」、`break` した回は `Q` で「`u0` 個足した環境のまま」と言う。内の `break` は内の `each` が
  受け止めて `nil` を返すので、外のブロックから見ると `pairs_each_add` と同じく1歩で済む
- `leadCount p a n`: 前から続けて成り立つ個数（`u0` を仕様で計算するのに使う。`leadCount_spec` で「そこまでは成り立ち、次は
  成り立たない」）
- `sumEnv`: `u` 個足したあとの環境（`u = 0` なら元のまま。`Env.set` が鍵を先頭へ移すので形が違う）

### 直接ブロックつきで呼ぶ形

`h.each_slice(k) { |s| … }` は `sendBlock_hash_enum` で `Hash#each_slice&` の呼び出しになり、`hash_each_slice_stopsET`
（`ChunkStopsET`）をそのまま使える。新しい補題は要らなかった。外のブロックの `break` は `callBlockO_brkOut` が受け止める。

### 仕様の例（`tests/programs/hash_slice_cons_direct.rb`・`Specs/HashSliceConsDirect.lean`）

- `hash_slice_vals_upto_call`: `h.each_slice(k) { |s| s.each { |kv| break if kv[0] > m; t += kv[1] } }` は、区切りごとに、キーが
  `m` を超える最初の組の手前までの値を足したものの和を返す
- `hash_cons_keys_first_call`: `h.each_cons(k) { |w| break if c >= m; c += 1; w.each { |kv| t += kv[0] } }` は、前から
  `min S m` 個の窓の組のキーを全部足したものを返す（`S = L + 1 - k`）

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 内の `break` が値を持ち、外がその値を使う形（`x = s.each { |kv| break kv[1] if … }`）
- `pairs_each_add_upto` の条件を一般の述語にした形（`kv[0] > m` のほかの比較）
