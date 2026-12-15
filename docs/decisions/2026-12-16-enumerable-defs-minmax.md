# Spinel の Enumerable の Ruby 定義と組み込みの minmax・minmax_by・flat_map の一致（2026-12-16）

docs/decisions/2026-12-15-enumerable-defs-more.md の続き。そこで残した `tests/programs/enumerable_defs.rb` の `minmax`・`minmax_by`・
`flat_map` について、受け手が配列のときに意味論の組み込みの `Array` のメソッドと結果（値と状態）がちょうど一致することを示した。
Ruby のファイル・意味論・`harness/ast.rb` は変えていない。

## 示したこと

`lean/SpinelSem/Specs/EnumerableDefs.lean` の `*_eq_builtin`:

- `minmax`（ブロックなし）: 要素がどれも Integer の配列のとき。組み込みの `Array#minmax` は `[self.min, self.max]`
  （`rb_ary_minmax`）で、Spinel の定義は1つずつ `x <=> min`・`x <=> max` で比べる。どちらも `[min, max]` の新しい配列を1つ作る
- `minmax_by`: ブロックが状態を変えずに Integer のキー `kf x` を返すとき。組み込み（CRuby の `minmax_by_i` の写し `enumMinmaxByE`）は
  要素を2つずつ組にし、組の中でキーを比べてから、小さい方を min と、大きい方を max と比べる。Spinel の定義は1つずつ min・max と比べる。
  比べ方が違っても、どちらもキーが最小の最初の要素とキーが最大の最初の要素を返すことを、組の1歩が逐次の2歩と同じになる補題
  （`byPick_pair_min`・`byPick_pair_max`）で示した。値は `min_by`・`max_by` の値 `byVal` と同じ
- `flat_map`: ブロックが状態を変えずに値 `q x` を返し、その値が「いまのヒープの配列」か「`Array` でない値」のとき（`FlatPiece`）。
  組み込みは配列の要素を while で1つずつ `<<` し（`enumConcatE`、`concat_loop_run`）、Spinel の定義は `out.concat(v)` で足す。
  どちらも新しい配列を1つ作り、各要素の `FlatPiece` の列をつないだものになる。while の添字が収まるように、Spinel のモードでは
  足す配列の長さが int64 に収まることを前提にする

組み込みの側の結果は、新しい `lean/SpinelSem/ArrMinmaxFlatLemmas.lean`（`minmax`・`flat_map`・配列の `concat`）と
`Specs/EnumerableDefs.lean` の `arr_minmax_by_call`（`min_by` の `byPick`・`byVal` を使うので Specs に置いた）に書いた。

## 残したもの

- `flat_map` のブロックが新しい配列を作る場合（`{ |x| [x, x] }` など）: ブロックが状態を変えない前提では書けない。
  ヒープを伸ばすブロックの仕様の書き方（`ArySet` の「ほかの番地を変えずに伸びる」形など）から決める
- `minmax` のブロックつき: 組み込みは意味論の対象外（`Enumerable#minmax with a block`）なので比べられない
- 整数でない要素・キー（Float・String）の `minmax`・`minmax_by`
