# 内の each の break が値を持ち、抜ける条件が一般の式の形（2026-12-10）

## 背景

docs/decisions/2026-12-08-hash-slice-cons-direct.md で、Hash の `each_slice(k)` を直接ブロックつきで呼び、区切りを
`s.each { |kv| break if kv[0] > m; t += kv[1] }` で回す仕様を示した（`pairs_each_add_upto`）。次の候補として次の2つを挙げていた。

- 内の `break` が値を持ち、外がその値を使う形（`x = s.each { |kv| break kv[1] if … }`）
- `pairs_each_add_upto` の条件を一般の述語にした形（`kv[0] > m` のほかの比較）

## 決めたこと

意味論は変えず、補題と仕様の例を足した。2つの候補を1つの一般の補題で済ませた。

### 一般の補題（`lean/SpinelSem/HashSliceConsDirectLemmas.lean`）

- `pairs_each_add_until`: `ps.each { |kv| break w if cond; t += kv[sel] }` の形。条件と `break` の部分は任意の `cb : RubyM Value`
  （`if cond then break w else nil`）で、前提は「`u0` 番目より前の組では状態を変えずに値を返し、`u0` 番目の組では状態を変えずに
  `break w` する」ことだけ。条件の形（比べる要素・比べ方・ほかの変数）は問わない。結論は、環境が `u0` 個足したもの（`sumEnv`）、
  結果の値が、回し切れば区切りの配列、`break` したら `w`
- `pairs_each_add_upto` は主張を変えずに `pairs_each_add_until` の系として証明し直した（`cb` を `if kv[bsel] > m then break else nil`、
  `w` を `nil` にする。do 記法の形の違いは `bind_assoc`・`RubyM.ite_bind` でそろう）。証明の重複が1つ減った
- 補題の中で状態を書くために `untilSt`（`u` 個足した環境に `kv` を束ねた状態）を足した

### 仕様の例（`tests/programs/hash_slice_break_val.rb`・`Specs/HashSliceBreakVal.lean`）

- `hash_slice_break_key_call`: `h.each_slice(k) { |s| x = s.each { |kv| break kv[0] if kv[0] > kv[1]; t += kv[1] };
  t += x if x.is_a?(Integer) }` は、区切りごとに、前からキーが値以下で続く組の値と、そのあとにキーが値より大きい組があれば
  そのキーを足したもの（`sliceBreakKeySum`）の和を返す。条件は組のキーと値の比較で、`break` の値は組のキー。内の `each` は回し切ると
  区切りの配列を返すので、外は `is_a?(Integer)` で `break` したかを見分ける

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- `each_cons` の窓で同じ形（`pairs_each_add_until` はそのまま使える）
- 内のブロックの足す部分（`t += kv[sel]`）も一般の式にした形
