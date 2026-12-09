# Hash の each_slice・each_cons の区切り・窓で、内の each が値つきの break で抜け、本体が外の配列に積む形（2026-12-10）

## 背景

docs/decisions/2026-12-10-cons-break-push.md で、配列と Range の `each_cons` の窓を `w.each { |y| break y * 2 if y < 0; r << y }` で
回し、外の配列に積む形を示した。次の候補として、同じ積む形を Hash の `each_slice`・`each_cons` の区切り・窓に当てはめた例を
挙げていた。

## 決めたこと

意味論は変えず、新しい一般の補題も足さずに、仕様の例を2つ足した。

- `tests/programs/hash_slice_cons_break_push.rb` の `hash_slice_break_push(h, k)`:
  `r = []; h.each_slice(k) { |w| x = w.each { |kv| break kv[1] if kv[1] < 0; r << kv[0] }; r << x if x.is_a?(Integer) }; r`。
  外は `hash_each_slice_stopsET`（`ChunkStopsET`）で、ブロックが書き換えてよい番地を `r` の配列だけにする（`W := (· = ra)`）。
  回しているあいだ一時的に書き換わる番地 `T` は Hash の番地で、`r` の配列とは別なので、外の不変条件（`r` の中身）は崩れない
- 同じファイルの `hash_cons_break_push(h, k)`: `h.each_cons(k) { |w| ... }` で、内は同じ。外は `hash_each_cons_stopsET`
- 区切り・窓の中は、仕様のファイルの `win_push_kv`（内は `elems_each_push_untilN`）。区切り・窓の要素は組の配列なので、
  `kv[1]`・`kv[0]` は組の配列を読む。組の配列は呼び出しの後に作る（番地が `r` の配列より後ろ）ので、`r` に積んでも組は変わらない
  （`assocR_kv`）

仕様は、区切り・窓ごとに積む列（前から値が 0 以上で続く組のキーと、次の組があればその負の値）をつないだものが `r` の中身になること。
足し算をしないので、整数のモードに収まる前提は要らない。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 外も `<<` 以外の書き換え（`Hash#[]=` など）にした形
- 内の本体が受け手の Hash 自身を読む形（`h[kv[0]]` など、一時的に書き換わる番地を読む）
