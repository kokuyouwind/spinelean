# while の中の next の仕様（2026-12-11）

## 背景

docs/decisions/2026-12-11-loop-next.md の次の候補に、「`while` の中の `next` を使う仕様の例」を残した。意味論の `whileLoop` は
本体の `next v` を成功と同じに扱って次の回へ進む。ところが while の不変条件の補題（`RubyMLemmas` の `whileLoop_of_inv`、
`WhileBreakLemmas` の `whileLoop_of_inv_brk`、`BlockCtlLemmas` の `whileLoop_of_inv'`）は、どれも本体の1回が成功する（`.ok`）か
`break`（または `next`・`break` 以外の失敗）で止まることを前提にしていて、`next` で回を切り上げる while には使えなかった。

## 決めたこと

- 意味論は変えない。
- 新しいファイル `WhileNextLemmas` に `whileLoop_of_inv_next` と `whileM_inv_next_eq` を足した。本体の1回は「成功するか `next v` で
  抜けて不変条件 `P` を保ち、減っていく量 `μ` が減る」か「`break w` で抜けて `Q w` が成り立つ」のどちらかで、条件が偽になったときは
  `Q nil` が成り立つ、を前提にする。結論は「while は値 `w` で終わり `Q w` が成り立つ」。`whileLoop_of_inv_brk` と違って `Q` が while の
  値も受けるので、`x = while ... end` の値も言える。
- 既存の `whileLoop_of_inv_brk` などは書き換えていない。`next` を使わない本体なら `whileLoop_of_inv_next` の前提の `Or.inl` で同じことが
  言えるが、それらは `RubyMLemmas`・`WhileBreakLemmas` という依存の根に近いファイルにあり、系に書き直すと多くのファイルを作り直す
  ことになるため。
- 仕様の例は `tests/programs/while_next.rb`。
  - `odd_sum(n)`: `while i < n` の本体で `i += 1` のあと偶数を `next` で飛ばし、奇数を `s` に足す。条件が偽になって抜け、
    1 から `n` までの奇数の和 `((n + 1) / 2)^2` を返す（`odd_sum_call`。`n < 2^31` で和が Spinel モードでもあふれない）。
  - `first_multiple(n, d)`: `d` の倍数でない数を `next` で飛ばし、最初の倍数を `r` に覚えて `break` する。`0 < d` なら、`d ≤ n` のとき
    `d`、ほかは `nil` を返す（`first_multiple_call`）。
- 代入した変数が環境の先頭に来る（`Env.set`）ので、`next` で抜けた回と最後まで進んだ回とで変数の並びが違う。不変条件は2つの並びの
  どちらか、とした（`loop_next` と同じ）。減っていく量は `n - i` を環境から読む。
- `r = while ... end`（while を値として使う形）は `spinel-sem lean-src` が「while in expression position」で読めないので、テストでは
  `r` に代入してから `break` する形にした。

## Spinel との差

なし。`while_next.rb` は CRuby・Spinel・意味論が一致した。

## 次の候補

- `x = while ... end` を `lean-src` で読めるようにする（意味論の `whileM` は値を返すので、翻訳の側だけ）
- `slice_both` の `L < k` の場合（区切りが1つで大きさが組の数）を定理に含める
- `until`・`begin ... end while` の中の `next` の仕様の例
