# 段階124: Enumerator を受け手にした、ブロックなしの Enumerable の呼び出し

docs/decisions/2026-12-07-enumerator-chain.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_each_slice_enumr`**・**`enumr_each_cons_enumr`** | ブロックなしの `e.each_slice(n)`・`e.each_cons(n)`（`e` は Enumerator、`0 < n < 2^62`）は、受け手 `e` とメソッドの名前と `n` を覚えた Enumerator をヒープの末尾に作る（`EnumrChainLemmas.lean`） |
| **`enumr_slice_size_enumr`**・**`enumr_cons_size_enumr`** | その Enumerator の `size` は、受け手の Enumerator の `size` が `m` なら `(m + (n - 1)).fdiv n`・`max (m + (1 - n)) 0` |
| `enumr_size_arg_enumr`・`enumrRecvSizeE_enumr`・`builtinEnumTarget_enumrEachSliceNB`・`builtinEnumTarget_enumrEachConsNB` | 上の補題の部品 |
| **`Specs.EnumeratorChainSpec.pair_count_call`** | `n.times.each_slice(2).size` は `(max n 0 + 1) / 2`（`tests/programs/enumerator_chain_spec.rb`、`n < 2^61`） |
| **`Specs.EnumeratorChainSpec.window_count_call`** | `xs.each.each_cons(k).size` は `max (L + 1 - k) 0`（`L`・`k` が `2^61` 未満） |

## 主張の変更

凍結した主張は変えていない。既存の補題を次のとおり変えた（意味論の本体を変えたため）。

- `wi_nextOkNil`（`WithIndexLemmas.lean`）: 前提に `hmeth : Env.lookup fs enumrMeth = .sym "with_index"` を足した。`%next_ok` が受け手の
  Enumerator の場合に自分の覚えたメソッドの名前も見るようになったため。呼ぶのは `wi_enum_src` だけで、そこでは `EnumObj` から出る
  `hmeth` を渡すので、`wi_enum_src` の主張は変わらない
- `enumrMapBody`・`enumrSelBody`・`enumrRejBody`・`enumrFilterMapBody`（`builtinEnumTarget_enumrMap` などの右辺）: ブロックがないときの枝を
  意味論の対象外から `enumrNewE f .nil`（Enumerator を作る）にした。ブロックつきの枝は同じなので、それを使う補題の主張は変わらない

## 意味論の範囲

- Enumerator の Enumerable の本体のうちブロックの要るもの（`enumrWrapNames`: `map`・`collect`・`select`・`filter`・`find_all`・`reject`・
  `filter_map`・`flat_map`・`each_slice`・`each_cons`・`each_with_object`・`reverse_each`）を、ブロックなしなら Enumerator を作るようにした
  （それまでは意味論の対象外）
- 対象外にしたもの: Enumerator を受け手にした `each_slice`・`each_cons`・`reverse_each` の Enumerator の `next`・`peek`（`enumrNextOkE`）
- テストプログラム: `enumerator_chain.rb`（CRuby・Spinel・意味論で一致）、`enumerator_chain_more.rb`（`spinel-refuses`）、
  `enumerator_chain_spec.rb`
