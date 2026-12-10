# 終わりのない Range の繰り返しが終わらない仕様（2026-12-11）

## 背景

docs/decisions/2026-12-11-hash-slice-both.md の次の候補に、「Range の繰り返しが終わらない仕様」を残した。終わらない仕様は、
配列を伸ばし続ける `each`・`each_cons`・`map` などで書いた（docs/decisions/2026-12-10-array-each-grow.md、
docs/decisions/2026-12-11-array-iter-grow.md）。Range では、終わりのない Range が `break` まで値を渡し続ける形（`each_endless_stops`・
`inf_step_breaks`）だけがあり、抜けないときに終わらないことは言えていなかった。

## 決めたこと

- 対象は、終わりのない値を渡し続ける3つの繰り返し。
  - `(a..).each`（`frangeNext` の `hi = nil` の枝。`a + i` を渡す。Fixnum の検査はない）
  - `(a..).step(d)`（`infStepO`。`a + i * d` を渡し、値が Fixnum を越えたら意味論の対象外）
  - `(..b).reverse_each`（`infStepO` で `b` から幅 `-1`）
- 一般の補題は新しいファイル `EndlessFuelLemmas` に置いた。`each_endless_outOfFuel` と `infStepO_outOfFuel` は、上限より前のどの回でも
  ブロックが成功すれば上限で尽きる（`.outOfFuel`）。`blockLoop_outOfFuel`（`ArrIterGrowLemmas`）の当てはめ。`infStepO_breaks` は
  `inf_step_breaks`（`a.step(nil, d)` だけ）を `infStepO` の形に一般化したもので、`(a..).step(d)` と `(..b).reverse_each` の `break`
  にも使える。`blockSendO_endless_step`・`blockSendO_beginless_reverse_each` は呼び出しを `infStepO` に開く（`rfl`）。
- 仕様の例は `tests/programs/endless_range_hit.rb`。`count_to(a, m)`・`count_down_to(b, m)`・`step_hits(a, d, m)` は、渡った値が `m` に
  当たったら `break` し、それまでの回数を返す。当たるときの回数（`*_call`）と、当たらないときにどの上限でも尽きること（`*_outOfFuel`）を
  両方証明した。テストプログラムは当たる引数でだけ呼ぶ（当たらないと CRuby・Spinel も終わらない）。
- 3つのブロックは同じ形（`{ |y| c += 1; break if y == m }`）なので、ブロックの1回を `hit_blk` に1度だけ証明した（引数名 `y` と、
  `c` 以外の環境 `R` を受ける）。
- `step_hits` の値はあいだにある（`a` と最後の値の間）ので、両端が Fixnum なら途中も Fixnum（`fix_between`）。前提は端だけにした。
  幅が 0 でなければ値はどれも違うので、`a + n * d = m` の `n` で `n + 1` 回目にはじめて当たる。
- 回数を数える `c` が Spinel モードであふれないよう、上限 `c.fuel < 2^62` を前提にした（`echo_forever_outOfFuel` と同じ）。

## Spinel との差

なし。`endless_range_hit.rb` は CRuby・Spinel・意味論が一致した。

## 次の候補

- `slice_both` の `L < k` の場合（区切りが1つで大きさが組の数）を定理に含める
- `loop do ... end` や `Integer#upto`（終わりのある繰り返し）を伸ばし続ける形など、ほかの繰り返しが終わらない仕様
- 始まりが Integer で終わりが Float の無限大の Range（`(1..INF).each`）も `frangeNext` で値を渡し続けるので、同じ形で言える
