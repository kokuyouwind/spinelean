# Hash の each_slice・each_cons の内の each の本体が Hash#[]= で書く形（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-cons-break-push.md では、区切り・窓を `w.each { |kv| break … if …; r << kv[0] }` で回し、
内のブロックの本体が外の配列に積む形を示した（一般の補題 `elems_each_push_untilN`）。
docs/decisions/2026-12-10-hash-slice-cons-lookup-hash.md の次の候補の1つが、内の each の本体が `Hash#[]=` で別の Hash に書く形だった。

## 決めたこと

意味論は変えず、一般の補題を1つ（`elems_each_hset_untilN`）と仕様の例を2つ足した。

- `ElemsEachSetLemmas.elems_each_hset_untilN`: `ps.each { |y| break w if cond; g[ke] = ge }` は、条件が成り立つ最初の要素（`u0` 番目）の
  手前までの、`kg (a + t)` から `vg (a + t)` への対応を、`g` が指す Hash に前から順に `hashInsert` で書き（`setL`）、`break` したら `w`、
  回し切れば配列を返す。`elems_each_push_untilN` の写しで、積む `arr_shovel_run` を書く `hash_set` に替えた。`g` の Hash は回す配列と
  別の番地で、その Hash を `each` で回している最中でないこと（`hash_set` は数 0 の Hash にだけ書ける）を前提にする
- `tests/programs/hash_slice_cons_inner_set.rb` の `hash_slice_inner_set(h, k)`:
  `g = {}; h.each_slice(k) { |w| w.each { |kv| break if kv[1] < 0; g[kv[0]] = kv[1] } }; g`。外は `hash_each_slice_stopsET` に
  `W := (· = ga)`。仕様は、区切りごとに前から値が 0 以上で続く組のキーから値への対応を前から書いたもの（`sliceInner`）
- 同じファイルの `hash_cons_inner_set(h, k)`: `h.each_cons(k)` で、値からキーへの対応を書く（`consInner`）。窓は重なるので、
  同じキーが何度も書かれる（後の値が残る）
- 区切り・窓の1回分は `win_set_kv`。キーと値の式は `kv[0]`・`kv[1]`（`kv_get0`・`kv_get1`）のどちらでもよいように、組の2つの整数から
  決まる関数 `fk`・`fv` で受ける

足し算をしないので、整数のモードに収まる前提は要らない。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- each_slice・each_cons の Enumerator の any?・uniq の仕様の例
- 内の each が受け手の Hash 自身を読んで別の Hash に書く形（`HashHas` を内の補題まで通す）
- 外のブロックが受け手の Hash に `Hash#[]=` で書こうとして例外になる形（回している最中のキーの追加）
