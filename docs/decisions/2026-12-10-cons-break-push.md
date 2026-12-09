# 配列と Range の each_cons の窓で、内の each が値つきの break で抜け、本体が外の配列に積む形（2026-12-10）

## 背景

docs/decisions/2026-12-10-arr-cons-break-val.md で、配列の `each_cons` と Range の `each_slice` の窓・区切りを
`w.each { |y| break y * 2 if y < 0; t += y }` で回す形を示した。次の候補として、内のブロックの本体を足し算以外の書き換え
（外の配列への `<<` など）にした形と、Range の `each_cons` に当てはめた例を挙げていた。

## 決めたこと

意味論は変えず、一般の補題を1つと仕様の例を2つ足した。

- 補題 `elems_each_push_untilN`（`lean/SpinelSem/ElemsEachPushLemmas.lean`）:
  `ps.each { |y| break w if cond; r << ge }` は、条件が成り立つ最初の要素の前までの `ge` の値を `r` の配列に順に積み、
  `break` したら `w` を返す。`elems_each_add_untilN` と違い、ブロックはローカル変数を変えず、ヒープの番地 `ra`（`r` の配列）
  だけを書き換える。積んだ列は `pushL g a u`（`g a` から `u` 個）
- `tests/programs/cons_break_push.rb` の `arr_cons_break_push(a, k)`:
  `r = []; a.each_cons(k) { |w| x = w.each { |y| break y * 2 if y < 0; r << y }; r << x if x.is_a?(Integer) }; r`。
  外は `arr_each_cons_stopsGEF`（`ChunkStopsE`）で、ブロックが書き換えてよい番地を `r` の配列だけにする（`W := (· = ra)`）。
  `r` の配列は `each_cons` を呼ぶ前に作るので、呼び出しの後に作る窓の配列とも、受け手の配列とも番地が違う
- 同じファイルの `range_cons_break_push(lo, hi, k)`: `(lo..hi).each_cons(k) { |w| ... }` で、内は同じ。外は
  `range_each_cons_stopsGEF`

仕様は、窓ごとに積む列（前から 0 以上で続く要素と、次の負の要素があればその2倍）をつないだものが `r` の中身になること。
足し算の形と違い、整数のモードに収まる前提は負の要素の2倍についてだけでよい。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 外も `<<` 以外の書き換え（`Hash#[]=` など）にした形
- Hash の `each_cons`・`each_slice` の窓・区切りに、積む形を当てはめた例
