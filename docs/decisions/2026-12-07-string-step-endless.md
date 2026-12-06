# 段階122: 終わりのない String の Range の整数の幅の `step`（`break` で抜ける形）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階121 の次の候補から「終わりのない String の Range の
整数の幅の `step`」を選んだ。段階119 で `(b..).step(k) { ... }`（`k` は Integer）を意味論に入れた（`strStepO` が `walkEveryLoop` で
`StrWalk` を回す）が、補題は終わりのある形（`strStepO_inv`。最後まで回って受け手を返す）にしかなかった。証明だけの段階で、意味論・
`harness/ast.rb`・凍結した主張は変えていない。

## 何を言うか

CRuby 4.0.4 の `range_step` の String の枝は、`rb_str_upto_endless_each` の要素を `step_i_iter` で数え、`k` 個ごとにブロックに渡す。
終わりがないので自分では止まらず、ブロックが `break` で抜けるところまでを言う。終わりのない `a.step(nil, s)` の `inf_step_breaks`
（段階84）と、終わりのない String の幅の `str_plus_step_inf_breaks`（段階121）と同じ形にした。

`walkEveryLoop` は添字でなく `StrWalk` の状態を進めるので、`blockLoop_endless_stops` は使えない。そこで、終わりのある形の
`walkEveryLoop_inv` と同じ数え方で、途中で止まる形を新しく証明した。

- `StrWalk.pre w n`: 状態 `w` から先頭の `n` 個に渡す文字列（`n` 個より前に終わるか対象外になれば none）。`StrWalk.vals` と違い、
  終わりのない状態にも使える
- `walkEveryLoop_stops`: 先頭の並び `ss` から `pickEvery k d` で取った並びの、最後より前の要素ではブロックが成功するか失敗し、
  最後の要素では失敗すれば、繰り返しはその失敗で止まる
- `strStepO_breaks`・`str_step_breaks`: 失敗が `break v` なら、呼び出しは `v` を返す。先頭の `N * k + 1` 個が `f 0, f 1, ...` なら、
  `i` 回目にブロックに渡すのは `f (i * k)`（`pickEvery_range`）。終わりのある Range にもそのまま使える
- 終わりのない Range の並び: 始まりが数字だけなら `padNum w (b + i)`（`num_pre`。`w` は始まりの桁数）、ほかは `succ` を重ねた値
  （`succ_pre`。`succ` が意味論の対象外にならず空でないこと）。`strWalkInit_num_endless`・`strWalkInit_succ_endless` が場合分け
- `num_step_inf_breaks`・`succ_step_inf_breaks`: 上の当てはめ

幅 `k` は 1 以上で Fixnum に収まること（`strStepO` が Fixnum でない幅を対象外にしている）。0 以下の幅は、CRuby 4.0.4 では最初の
要素だけをブロックに渡し、あとは渡さずに進む（`walkEveryLoop` も同じ。終わりのない Range では止まらない）。最初の要素で `break` する
形は `k = 1` の形と変わらないので、ここでは扱わない。

## 仕様（`tests/programs/string_step_endless_spec.rb`・`Specs/StringStepEndlessSpec.lean`）

- `nth_step_walk_call`: `(a..).step(k)` で外の変数 `c` を数え、`c == m` で `break s`。`m` 番目 `f (m * k)` を返す（Spinel モードでは
  `m` が int64 に収まる前提）。`nth_step_num_call`（数字だけの始まりなら `padNum |a| (a の数 + m * k)`）と `nth_step_succ_call` は系
- `join_first_walk_call`: 外の変数 `s` に値をつなぎ、`m` 個で `break`。`f 0, f k, ..., f ((m - 1) * k)` をつないだ文字列を返す。
  `break` のあとも `s` が書き換えたまま残ることまで言う。`join_first_num_call` は系

テストプログラムは CRuby・Spinel・意味論で一致する（Spinel の T30 は String の幅と始まりのない Range で、整数の幅の終わりのない
Range は Spinel も正しい）。

## 対象にしなかったもの

- `step` の Enumerator の `size`（CRuby は nil。意味論は ArithmeticSequence でない Enumerator の `size` を対象外にしている）
- 回数が `2^970` を越える `ruby_float_step`、配列の `reverse_each` の Enumerator を包んだ Enumerator の `next`
- `succ` を重ねた値の具体的な形（`"a"` から `"z"`、`"aa"` と進む桁上がり）の一般の補題。仕様は `succ` を重ねた値 `f` で言う
