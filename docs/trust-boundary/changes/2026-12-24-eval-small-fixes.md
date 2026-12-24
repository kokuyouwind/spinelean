# min・max の比べる順、ブロックつきの Hash#delete、minmax の例外（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-eval-small-fixes.md](../../decisions/2026-12-24-eval-small-fixes.md)。

## 補題と定理

`lean/SpinelSem/HashDeleteBlockLemmas.lean`（公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `hash_delete_blk_found`: Integer のキーがあれば、`h.delete(x) { … }` はブロックを呼ばずに組を消し、その値を返す
- `hash_delete_blk_missing`: なければ Hash を変えず、ブロックに `x` を渡した値を返す
- `hashErase_of_lookup_none`・`dispatch_hash_key_int`: 上の2つで使う補題

## 主張の変更

なし。`arr_minmax_call`・`arr_minmax_strs_call`・`frange_minmax_call` は、`minmax` の本体が変わったので証明の `simp` に定義の名前を足した。
`Specs/UserCmpSort.lean` の `program_output` は、同じ Ruby のファイルについての同じ主張のまま（写した AST の `min`・`max` が `%lit_min`・`%lit_max` になった）。

## 意味論の範囲

- `Array#min`・`Array#max`（要素がユーザーのクラスのオブジェクト）: `<=>` の受け手と引数を CRuby に合わせた（`aryObjMinMaxE`）
- `[a, b].min`・`[a, b].max` と直接書いた形: `Array#%lit_min`・`Array#%lit_max`（`aryLitMinMaxM`）。順は前と同じ
- `Array#minmax`・`Range#minmax`: `max` を先に計算する（`enumMinmaxM`）
- ブロックつきの `Hash#delete` を足した（`hashDeleteBlkM`）

## 信頼する基盤

`harness/ast.rb` が、自作の `<=>` があるファイルの `[a, b].min`・`[a, b].max` を `%lit_min`・`%lit_max` と読む（`lit_min_max?`）。
`harness/generator_check.rb --kind mixin` が CRuby と比べる。
