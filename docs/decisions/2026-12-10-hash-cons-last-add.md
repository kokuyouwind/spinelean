# Hash の each_cons で窓の最後のキーを書き換える仕様と、要素1つの配列で pad_last が終わらない仕様（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-cons-set-break-add.md の次の候補に、次の2つを残した。

- 窓の最後のキーを書き換えて、書き換えた値が後の窓に入る形と、そのあと新しいキーを足す形
- 要素が1つの配列で `pad_last` が終わらないことの仕様（「どの fuel でも尽きる」と言う形。前例がない）

## 決めたこと

### 窓の最後のキーの書き換え

- 1つめの候補の前提は誤りだった。CRuby で確かめると、窓の最後のキーを書き換えても後の窓には書き換える前の値が入る。
  `Enumerable#each_cons` は `each` が渡した組を配列 `[k, v]` のまま窓のバッファにためるので、もう読んだ組を
  書き換えても窓の中身は変わらない。書き換えが後の窓に入るのは、まだ読んでいない組を書き換えたときだけ
  （docs/decisions/2026-12-10-hash-cons-rewrite.md の `cycle_vals`）。
- そこで仕様の例は、書き換えた値が後の窓に入らないことを示す形にした。`tests/programs/hash_cons_last_add.rb` の
  `cons_last_add(h, k, m)` は `h.each_cons(k) { |w| break if c >= m; h[w[-1][0]] = w[0][1]; c += 1 }` のあと `h[-1] = c` を
  実行して `c` を返す。後の窓が書き換えた値を読むなら、Hash の値ははじめの `k - 1` 個の繰り返しになるはずだった。実際は元の値を
  `k - 1` だけ後ろにずらしたもの（`shV`）になる。
- `Specs.HashConsLastAdd.cons_last_add_call` は段階197 の `cons_set_break_add_min_call` の写し。`hash_each_cons_mut` の読む組の列
  `F` は元の Hash のままで、`hread` は「`i` 番目の組を読むときには、まだ `i` 番目のキーを書き換えていない」ことになる。新しい一般の
  補題は要らなかった。窓の最初と最後の組の取り出しは `assocConsR_ends` にまとめた。

### 要素1つの配列で `pad_last` が終わらない

- 意味論の評価器は繰り返しの上限（`c.fuel`）を持ち、上限で `.outOfFuel` になる。「どの上限でも `.outOfFuel` になる」ことを、
  意味論でもその呼び出しが終わらないことの言い方にした。
- 一般の補題 `sliceLoop_outOfFuel`・`eachSliceO_outOfFuel`（`ArrSliceGrowLemmas`）: 上限より前のどの回でも満ちた区切りがあって
  ブロックが成功すれば、組み込みの `Array#each_slice` は上限で尽きる。
- `Specs.ArraySlicePadLast.pad_last_single_outOfFuel`: 中身が `[x]` で `2 ≤ k` なら、`pad_last(xs, k)` はどの上限でも
  `.outOfFuel` になる。前提 `c.fuel < 2^62` は、数える `c` が Integer に収まる範囲（Spinel モードではその先で数があふれる）。
- テストプログラムでは呼ばない（CRuby も終わらない）。

## Spinel との差

`hash_cons_last_add.rb` は CRuby・Spinel・意味論が一致した（Spinel も組を読んだときの値で窓を作る）。

## 次の候補

- まだ読んでいない組と読み終えた組の両方を書き換える形（窓の最初のキーを書き換えつつ、先の組も書き換える）
- 終わらないことの仕様をほかの繰り返しに（ブロックが受け手の配列を伸ばし続ける `Array#each`・`each_cons` も、`eachSliceO_outOfFuel`
  と同じ形で「どの上限でも尽きる」と言える）
