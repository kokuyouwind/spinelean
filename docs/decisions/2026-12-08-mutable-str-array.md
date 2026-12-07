# 書き換えできる String を含む配列の sort・min・max・include?（2026-12-08）

## 背景

[組み込みのメソッドが返す新しい String を書き換えられるようにする](2026-12-08-fresh-results.md) で、`split`・`chars` の要素や
`i.to_s` が書き換えできる String（ヒープの `strBuf` への参照）になった。ところが配列の `sort`・`min`・`max` は要素がどれも
文字列の値（`.str`）のときしか扱わず、`include?`・`count(x)`・`delete(x)` は書き換えできる String と文字列の値を比べると
「ヒープを読まない計算に渡した」として意味論の対象外にしていた。そのため `words = s.split(" "); words.sort` のような、
ふつうの Ruby でよく書く形が止まっていた。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 決めたこと

- `Array#sort`・`min`・`max`（`arraySendO`）: 要素がどれも String（文字列の値か書き換えできる String）なら、中身を読んで
  `strBefore`（`rb_str_cmp` と同じ辞書順）で比べ、結果には要素そのもの（参照）を返す（`strPairsH?`・`strPairsMin`・`strPairsMax`）。
  CRuby の `ary_min_opt_string`・`ary_max_opt_string`・`sort_2` は、要素がどれも `T_STRING` なら中身で比べ、書き換えできる
  String も `T_STRING` なので同じ道を通る。`min`・`max` は前のものより真に小さい（大きい）ときだけ入れ替えるので、等しい中身が
  いくつあっても最初のものを返す（Spinel も同じ。テストプログラムで確かめた）
- `sort` は CRuby の並べ方が安定でないので、中身が等しく値として区別できる要素の組（別々の書き換えできる String、
  文字列の値と書き換えできる String）があれば意味論の対象外にする（`strPairsTie`）。同じ参照どうし、同じ文字列の値どうしは
  区別できないのでそのまま並べる
- `include?`・`count(x)`（`countEqE`）と `delete(x)`（`delEqE`）: 片方だけが書き換えできる String の組は、`strDeref` で中身を
  読んでから `==` で比べる（`String#==` は中身を比べる）。両方がヒープのオブジェクトの組は、もともと `eqH` が中身で比べていた
- これまでの文字列の値だけの配列の手順は変えていない（`strsOf?` の場合を先に調べる）

## 入れなかったもの

- 中身が等しい別々の書き換えできる String を含む配列の `sort`（上のとおり意味論の対象外）
- `sort_by`・`uniq`・`-`・`index` など、ほかの比べるメソッドに書き換えできる String を渡すもの
- ASCII でない文字（意味論の String はエンコーディングを持たない）

## 凍結した定理

主張は変えていない。意味論の変更は `arraySendO` の `sort`・`min`・`max` に場合を足したことと、`countEqE`・`delEqE` の
最後の場合で比べる前に `strDeref` を当てたことだけで、凍結した定理はこれらに依らない。
