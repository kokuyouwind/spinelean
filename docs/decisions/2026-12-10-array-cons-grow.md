# ブロックが受け手の配列を伸ばす配列の each_cons（2026-12-10）

## 背景

docs/decisions/2026-12-10-array-slice-grow.md で、組み込みの `Array#each_slice` のブロックが受け手の配列を伸ばす形を CRuby に合わせ、
仕様の例を示した。その次の候補の1つが、配列の `each_cons` でブロックが配列を伸ばす形だった。

CRuby の `Array` は `each_cons` を持たず、`Enumerable#each_cons`（enum.c の `enum_each_cons`）を使う。

1. 窓の大きさ `n` より受け手の `size` が小さければ、何もせずに受け手を返す（`enum_size_over_p`）
2. `each` で要素を集め、`n` 個たまるたびに窓の写しでブロックを呼ぶ（`each_cons_i`）。`Array#each` は毎回いまの長さを読み直すので、
   ブロックが足した要素も窓に入って回る

意味論の配列の `each_cons` は Enumerable の本体（`arrEachConsBody`）で、窓を組み立てるブロック（`consBlkE`）を配列の組み込みの
`each`（`arrNext` で毎回いまの配列を読む）に渡す。2 は意味論も同じ動きをする。1 は意味論にないが、受け手が `n` より短ければ窓が
満ちず利用者のブロックは呼ばれないので、組み込みの受け手では見分けがつかない（`size` を定義するクラスの `each_cons` はこれまで
どおり意味論の対象外）。なので意味論は変えていない。差分テストで CRuby・Spinel・意味論が一致することを確かめた。

## 決めたこと

- これまでの配列の `each_cons` の補題 `arr_each_cons_stopsGEF` は、呼んだ時点の配列 `ys` を固定し、利用者のブロックが受け手の配列を
  書き換えないことを求めていた。読む要素の列 `F` を前もって与え、利用者のブロックの不変条件 `J` が配列の中身を言う形
  `arr_each_cons_grow` を足した。前提は、`j = i + 1 - n` 個の窓を渡したあとの配列の `i` 番目が `F[i]`（`hread`）で、窓を全部
  渡したあとの配列の長さが `F.length` 以下（`hend`）。証明は `each_arr_stops` を、配列が書き換わる形の `each_arr_mut` に
  置き換えただけ。窓を組み立てるブロックの1回ぶん（`cons_blk_stepB`）は `ys` を `F` にしてそのまま使える
- `arr_each_cons_stopsGEF` は、`J` に「配列は `ys`」を足した不変条件で `arr_each_cons_grow` から主張を変えずに証明し直した
- 仕様の例 `tests/programs/array_cons_grow.rb` の `repeat_cons(xs, k, m)`（`xs.each_cons(k) { |w| xs << w[0] if xs.size < m }; xs`）。
  `j` 番目の窓が足すのは `j` 番目の要素で、足した位置は `L + j`（`L` は呼んだ時点の長さ）なので、`0 < k ≤ L ≤ m` なら配列は
  はじめの要素を繰り返して `m` 個まで伸びる（`(List.range m).map (fun j => xs[j % L])`）

## Spinel との差

なし（Spinel も配列の `each_cons` で足した要素を回す）。

## 次の候補

- 満ちていない最後の区切りで受け手の Hash に書く形、既にあるキーの書き換え（docs/decisions/2026-12-10-array-slice-grow.md の残り）
- Range・Hash の `each_cons` の補題も読む要素の列を `J` で言う形に（Hash は既にあるキーの書き換えで中身が変わる）
