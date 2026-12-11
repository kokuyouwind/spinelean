# 書き換えのない Hash の find が返す組を組の列として読む（2026-12-11）

## 背景

docs/decisions/2026-12-11-pair-read.md で、ヒープから値をたどって組・組の列に読み戻す `readPair`・`readPairs` を定め、Hash を回す途中で
書き換える `find` の例（`cycle_find` など）に当てはめた。次の候補に「`readPairs` を書き換えのない Hash の `find` にも当てはめる」を
残していた。書き換えのない `find` の仕様は、まだ番地で言う形（`assocConsR`・`assocSliceR`・`arrGet … b = some [x, y]`）のままだった。

## 決めたこと

意味論も補題も変えない。書き換えのない Hash の `find` の仕様3つに、戻り値を組・組の列で言う系を足す。元の定理は残す。

- `Specs.ArrHashSliceConsFindBreak.hash_cons_find_break_add_pairs`: `h.each_cons(n).find` で見つけた `i` 番目の窓は
  `(es.drop i).take n`（`assocConsR_readPairs`）
- `Specs.ArrHashSliceConsAnyBreak.hash_slice_find_break_add_pairs`: `h.each_slice(n).find` で見つけた `i` 番目の区切りは
  `(es.drop (i * n)).take n`（`assocSliceR_readPairs`）
- `Specs.RangeHashFind.first_val_over_pair`: `h.find { |k, v| v > t }` の戻り値を `readPair` で読むと、値が `t` より大きい最初の組
  （`ps.find?` を値に写したもの）。見つからなければ戻り値は nil で `readPair` も `none` なので、場合分けのない1つの等式で言える

回す間に Hash を書き換えないので、読み戻した組は呼び出しの前の Hash の組の列 `es` の一続きの部分そのもので、書き換える例のような
`carryIdx`・`j % K` の言い直しは要らない。新しい補題のファイルは作らず、それぞれの Ruby のファイルの仕様（`Specs/`）の末尾に足した。

## 次の候補

- 配列の `each_cons`・`each_slice` の `find` が返す窓・区切り（`arrGet` で言っている）を値の列で言う系
- Hash の `each_with_index`・`each_with_object` の書き換えのない `find` が返す組を `readPair` で言う系
