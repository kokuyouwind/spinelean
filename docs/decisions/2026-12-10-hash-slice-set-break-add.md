# Hash の each_slice で既にあるキーを書き換えてから break で抜け、そのあと新しいキーを足す仕様（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-full-add.md で `hash_each_slice_mutL` を足し、満ちた区切りのブロックが抜けたとき（`Q`）と満ちていない
最後の区切りのブロックが抜けたとき（`Ql`）を分けた。そのとき次の候補として「満ちた区切りのブロックが `break` で抜けたあと受け手に新しい
キーを足せる（`each` の数が戻っている）ことを、書き換えのある形で言う仕様」を残した。それまでの `slice_count_then_add`
（docs/decisions/2026-12-09-hash-break-restore.md）はブロックが Hash を書き換えない形だった。

## 決めたこと

- 仕様の例 `tests/programs/hash_slice_set_break_add.rb` の `slice_set_break_add(h, k, m)`。
  `h.each_slice(k) { |s| break if c >= m; h[s[0][0]] = c; c += 1 }` のあと `h[-1] = c` を実行して `c` を返す。
- キーが `0..L-1` の Hash で `m * k < L` なら、前から `m` 個の区切りがそれぞれ自分の最初のキー `j * k` の値を `j` に書き換え
  （既にあるキーなので例外にならない）、`m` 番目の区切りで `break` する。`m` 番目の区切りは満ちていることも、満ちていない最後の区切り
  のこともあるので、`hash_each_slice_mutL` の `Q` と `Ql` の両方を使う。どちらでも抜けたあとの数は 0 で、`h[-1] = c` は新しいキーを足せる。
- `Specs.HashSliceSetBreakAdd.slice_set_break_add_call`。区切りのブロックの計算は、Hash の数（1 か 0）を引数にした1つの補題
  （`hblk`）にまとめ、満ちた区切りと最後の区切りで使い回した。要素が `k` 個より少ない Hash では区切りの大きさが要素の数になるので、
  証明の中では大きさ `n` で言い、最後に `cntV` が `m = 0` で元の値に戻ることで `k` の形に直した。
- `m * k < L` の外（回し切るとき）は、テストプログラムの最後の例で見るだけにした。

## Spinel との差

整数の値の Hash では CRuby・Spinel・意味論が一致した。同じメソッドを値が Integer の Hash と Symbol の Hash で呼び、ブロックが
区切りから取ったキーに代入すると、Spinel は実行時に `each_slice` を NoMethodError にした。下書き
`reports/2026-12-10-poly-hash-slice-set-nomethod.md`（束 T4）を足し、テストプログラムは値を Integer にそろえた。

## 次の候補

- 回し切ったあと（`break` しない）も新しいキーを足せることを、同じ形で言う仕様（`hash_each_slice_mutL` の成功の場合）
