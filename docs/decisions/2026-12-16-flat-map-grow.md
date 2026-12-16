# ヒープを伸ばすブロックの flat_map と、文字列の配列の minmax（2026-12-16）

docs/decisions/2026-12-16-enumerable-defs-minmax.md の続き。そこで残した2つについて、受け手が配列のときに Spinel の
builtins/enumerable.rb の定義（`tests/programs/enumerable_defs.rb`）と意味論の組み込みの `Array` のメソッドの結果（値と状態）が
ちょうど一致することを示した。Ruby のファイル・意味論・`harness/ast.rb` は変えていない。

## flat_map: ブロックがヒープを伸ばす場合

`{ |x| [x, -x] }` のようにブロックが新しい配列を作ると、状態を変えないブロックの前提（前の `flat_map_eq_builtin`）では書けない。
ブロックの仕様を次の形にした。

- ブロックは環境・出力・呼び出しの記録を変えず、ヒープの後ろに `ext x`（ヒープに置くものの列）を足して値 `q x L` を返す。
  `L` は足す前のヒープの長さで、`ext x` は `L` によらない（足すものの中身が新しい番地を指さない。整数・文字列などの配列を
  1つ作るブロックはこの形）
- 値の取り込み方 `FlatPieceAt`: もとのヒープについての `FlatPiece`（そこにある配列か `Array` でない値）か、ブロックが足した
  `ext x` の `j` 番目の配列（値は `.ref "Array" (L + j)`）

組み込み（`enumFoldE` で結果の配列を先に確保し、要素ごとに yield して `enumConcatE` の while で `<<`）と Spinel の定義
（`out = []` を先に作り、要素ごとに yield して `out.concat(v)`）は、どちらも結果の配列を先に1つ作ってからブロックを呼ぶ。
なので、ブロックが足すものは同じ順に同じ番地に並び、最後のヒープはどちらも `st.heap ++ [結果の配列] ++ (xs.map ext).flatten`
になる（`flat_map_grow_call`・`arr_flat_map_grow_call`・`flat_map_grow_eq_builtin`）。結果の配列はヒープの途中に残って
書き換えられるので、途中の番地の読み書き（`arrGet_mid`・`heap_set_mid`）と、足した列の読み出し（`arrGet_ext`）を使う。

前の `flat_map_call`・`arr_flat_map_call` は `ext x = []`・`q x L = q x` の系にして、証明を置き換えた（主張は同じ。
`flat_pure_grow` が前提を移す）。前の `flat_map_eq_builtin` もそのまま残る。

`ext x` が `L` による場合（`{ |x| [[x]] }` のように入れ子の新しい配列を作るブロック）は対象にしていない。足すものの番地が
前に足したものの長さで決まるので、最後のヒープを `flatten` で書けず、ヒープの伸び方を畳み込みで書く必要がある。

## minmax: 空でない文字列の配列

組み込みの `Array#minmax` は `[self.min, self.max]` で、文字列の配列の `min`・`max` は意味論の `strsMin`・`strsMax`
（CRuby の `ary_min_opt_string` の写し。前のものより真に小さい・大きいときだけ入れ替える）。Spinel の定義は1つずつ
`x <=> min`（`charsCmp`）が負なら入れ替え、`x <=> max` が正なら入れ替える。`charsCmp_swap` で後者を `strBefore max x` に
直すと、`strsMin`・`strsMax` と同じ畳み込みになる（`mmPickS`・`mmPickS_fold`・`minmax_strs_call`・`arr_minmax_strs_call`・
`minmax_strs_eq_builtin`）。空の配列は整数の場合（`ns = []`）と同じ値なので、文字列の定理は空でない配列だけにした。

文字列は書き換えできない値（`.str`）の場合だけ。書き換えできる String（ヒープの `.ref "String"`）の配列は、組み込みの
`min`・`max` が別の経路（`strRefPickO`）を通るので対象外のまま。Float の配列も対象外のまま（NaN の比較で `<=>` が nil になる）。

## 残したもの

- 入れ子の新しい配列を作るブロックの `flat_map`（上）
- 書き換えできる String・Float の配列の `minmax`、`minmax_by` の整数でないキー
