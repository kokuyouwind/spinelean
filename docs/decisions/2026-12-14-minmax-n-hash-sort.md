# min(n)・max(n) と、配列の配列・Hash のブロックなしの sort（2026-12-14）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md で「一部」だった Hash・Enumerator・Struct の `min(n)`・`max(n)` と、「未」だった Hash のブロックなしの `sort` を足す。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 配列の配列の比べ方

要素がどれも配列の配列（Hash の `to_a` を含む）の `sort`・`min`・`max`・`min(n)`・`max(n)` を、`Array#<=>`（`arrCmpE`。要素は Integer・String・
Symbol などの組み込みの値）で比べて扱う（`rowsOrder?`・`rowsPick?`・`rowsMinMaxN?`）。

- `sort`・`min(n)`・`max(n)` は、異なる要素の組がどれも `<=>` で Integer を返し、同じ中身の配列がなく、全体が厳密な全順序のときだけ扱う。
  CRuby の並べ方（`rb_nmin_run` やクイックソート）は等しい要素の順を決めず、`<=>` が nil のとき ArgumentError になる組も並べ方で変わるため。
  既にある `sortRankedO` と同じ考え方で、符号の表（`cmpOrderOk`）と挿入ソート（`idxSort`）を使う。
- `min`・`max` は CRuby の `ary_min_generic`・`ary_max_generic` と同じく先頭から順に比べ、等しいときは先のものを残す。
- `max(n)` は小さい順に並べて逆にした先頭の `n` 個。
- 対象外のもの（`<=>` が nil になる組、入れ子の配列を要素に含む配列、同じ中身の配列がある並べ替え）は、これまでどおり `outOfModel`。

## Enumerable の `min(n)`・`max(n)`

`enumMinM`・`enumMaxM` は、引数ありでブロックなしなら `to_a` を作って Array の `min(n)`・`max(n)` に渡す（Hash・Struct・Enumerator）。
ブロックつきは対象外のまま。Hash のブロックなしの `sort` は `to_a.sort`（Enumerable の本体）に渡す（`builtinEnumPlainNames`）。

## Spinel

CRuby・Spinel・意味論は `tests/programs/minmax_n_hash_sort.rb` で一致した（Spinel の差はなかった）。
