# 終わりが Float の無限大の Range の each（2026-12-11）

## 背景

docs/decisions/2026-12-11-endless-range-fuel.md で、終わりのない Range（`(a..).each` など）が `break` で抜けるか、抜けなければ
終わらないことを示した。次の候補に「始まりが Integer で終わりが Float の無限大の Range（`(1..INF).each`）も `frangeNext` で値を
渡し続けるので、同じ形で言える」を残した。

## 決めたこと

- 意味論は変えない。始まりが Integer で終わりが Float の Range の `each` は、CRuby の `range_each_func` と同じく `r_less(v, e)` が
  負（端を含めば 0 以下）のあいだ `v` を渡して `v.succ` に進む（`frangeNext`）。終わりが正の無限大なら、どの Integer も端より
  小さい（`cmpIntFloat` が `.lt`）ので、端を含むかによらず `a + i` を渡し続ける（`frangeNext_posInf`）。
- 新しいファイル `InfRangeFuelLemmas` に `each_posInf_stops`（ブロックが `N` 回目までに例外か `break` で抜ければそこで終わる）と
  `each_posInf_outOfFuel`（ブロックが上限より前のどの回でも成功すれば上限で尽きる）を足した。`each_endless_stops`・
  `each_endless_outOfFuel` の写しで、値の列の補題を `frangeNext_endless` から `frangeNext_posInf` に替えただけ。
- 仕様の例は `tests/programs/inf_range_hit.rb`。`inf = 1.0 / 0` を作り（`1.0 / 0` が `Float.Model.inf` になることは `rfl`）、
  `(a..inf).each`・`(a...inf).each` に `EndlessRangeHit` と同じブロック `{ |i| c += 1; break if i == m }` を渡す
  （ブロックの1回は `Specs.EndlessRangeHit.hit_blk` を再利用）。`a ≤ m` なら `m - a + 1` を返し（`count_to_inf_call`・
  `count_to_inf_excl_call`）、`m < a` ならどの上限でもその上限で尽きる（`*_outOfFuel`）。

## Spinel との差

なし。`inf_range_hit.rb` は CRuby・Spinel・意味論が一致した。

## 次の候補

- 終わりが負の無限大の Range（空の繰り返し）と、始まりが Float の Range の `each`（TypeError）の仕様の例
- `(a..INF).step(d)`・`(a..INF).each_slice(k)` など、終わりが無限大の Range のほかの繰り返し
