# ブロックつきの sort の残りと、gsub!・upto の Enumerator、feed

docs/decisions/2026-12-22-sort-enumerator-rest.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`sortBlockModeO_spinel`** | ブロックが純粋で「比べた値が 0 以下」が全前順序なら、Spinel モードの `xs.sort { }` の列は `List.mergeSort`（安定な並べ替え）の列。等しい組の値が違ってもよい（`SortBlockLemmas.lean`） |
| `spinelSortO_eq_mergeSort`・`spinelSortO_perm` | Spinel の手順の列は `List.mergeSort` の列。比べ方が順序にならなくても、元の列の並べ替え |
| `sendBlock_arr_sort_spinel` | `xs.sort { }` の呼び出しは、その列を持つ新しい配列をヒープの末尾に作り、`xs` は変えない |
| `mergeSort_filter`・`merge_mergeSort` | `List.mergeSort` は等しい要素の順を変えない。並べた列どうしのマージは、つないだ列を並べたもの |
| **`by_last_digit_call`** | `by_last_digit(xs)`（`xs.sort { \|a, b\| a % 10 <=> b % 10 }`）は、Spinel モードで1の位の順に安定に並べた新しい配列を返す（`Specs/SortBlockStable.lean`、tests/programs/sort_block_stable.rb） |
| `digits_sorted`・`digits_stable` | その列は元の列の並べ替えで1の位の順に並び、1の位が同じ要素の順は元のまま |

## 主張の変更

凍結した主張・既存の補題の主張は変えていない。`arySortBlockO` の引数（モード）が増えたので `arySortBlockO_congr`・`arySortBlockO_eventually` の
形が変わり、`enum_rewind` は証明だけを直した。

## 意味論の範囲

- 足した範囲: 等しい組のある・順序にならないブロックつきの `sort`・`sort!`（Spinel モードだけ。CRuby モードは対象外のまま）、新しいオブジェクトを
  作るブロックの `sort`（両モード）、`gsub!` の Enumerator の `with_index`・`each_with_index`・`to_a`・`map`・`select` など、2引数の `upto` の
  Enumerator、`Enumerator#feed`
- 誤りの修正: `s.gsub!(pat).lazy...` は、前は CRuby と違う中身に書き換えていた。意味論の対象外にした

テストプログラム tests/programs/sort_block_ties.rb・sort_block_stable.rb・gsub_bang_enumerator_with_index.rb・
spinel_bug_gsub_bang_enumerator.rb・upto_exclusive_enumerator.rb・enumerator_feed.rb、ランダム差分テスト harness/sort_enum_check.rb。

## 信頼する基盤

`harness/ast.rb` が `feed` を読むようにした。`harness/compare.rb` に、CRuby モードが対象外になることを期待する注釈
`# lean-out-of-model: cruby` を足した（CRuby の結果が環境で変わるプログラムを、Spinel と Spinel モードの意味論で比べるため）。
