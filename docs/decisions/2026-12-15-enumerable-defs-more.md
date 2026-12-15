# Spinel の Enumerable の Ruby 定義と組み込みのメソッドの一致の続き（2026-12-15）

docs/decisions/2026-12-15-enumerable-defs.md の続き。そこで全体の出力の定理でだけ確かめていた `tests/programs/enumerable_defs.rb`
の定義のうち、`filter_map`・`one?`・`tally`・`group_by`・`grep`・`grep_v` について、受け手が配列のときに意味論の組み込みの
`Array` のメソッドと結果（値と状態）がちょうど一致することを示した。Ruby のファイル・意味論・`harness/ast.rb` は変えていない。

## 示したこと

`lean/SpinelSem/Specs/EnumerableDefs.lean` の `*_eq_builtin`:

- `filter_map`・`one?`（ブロックつき）: ブロックが状態を変えずに `q x` を返すとき。`filter_map` はどちらも新しい配列を1つ作るので
  ヒープも同じ
- `tally`（Hash を渡さない）: 要素がどれも Hash のキーにできる種類の値（`hashKeyLike`）で、NaN が多くても1つで、数えた値が
  整数のモードに収まるとき（組み込みの `arr_tally_eql_call` と同じ前提）。Spinel の定義が最初に呼ぶ `__no_false(recv, nil, "Hash")`
  は何もしない（`no_false_nil`）
- `group_by`: ブロックが状態を変えずに Hash のキーにできる値 `q x` を返すとき（組み込みの `arr_group_by_eql_call` と同じ前提）。
  Spinel の定義の `(groups[k] ||= []) << x` は、キーがはじめて出たときに空の配列を作って Hash に入れてから `x` を足す。組み込みは
  `[x]` を作って入れる。どちらも同じ位置に同じ配列を1つ作るので、ヒープまで同じになる
- `grep(pat)`・`grep_v(pat)`（ブロックつきとなし）: `pat === x` が状態を変えずに、どの呼び出し先でも同じ値 `g x` を返すとき
  （Integer・Range・String などの組み込みの `===`）。ブロックつきはさらにブロックが状態を変えずに `q x` を返すとき

組み込みの側の結果は、新しい `lean/SpinelSem/ArrFilterGrepLemmas.lean`（`filter_map`・`one?`・`grep`・`grep_v`）と、既存の
`TallyGroupLemmas.lean`（`tally`・`group_by`）に書いた。`filter_take_succ'`・`countP_take_succ` は Specs から新しいファイルへ移した。

## 残したもの

- `minmax`・`minmax_by`: 比べる `<=>` の値と例外の枝を追うので、Integer の配列に限っても長い。次の候補
- `flat_map`: 状態を変えないブロックは新しい配列を返せないので、配列を返すブロックの場合は状態を変えない前提で書けない
  （ヒープに新しい配列を作るブロックの仕様の書き方から決める）
- `one?` のブロックなし・パターンつき、`tally(hash)`: 書いていない
