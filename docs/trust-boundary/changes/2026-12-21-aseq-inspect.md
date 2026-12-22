# ArithmeticSequence の inspect と Range#step の幅の省略

docs/decisions/2026-12-21-aseq-inspect.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`dispatch_aseq_form`** | ArithmeticSequence の `%aseq_form(t)` は自分を返し、フィールドの `@%form` を `t` にする |
| **`enumSt_aseq_form`** | `@%form` を書いても Enumerator の状態（`EnumSt`）は変わらない |
| **`range_mod_aseq`** | `(a..b) % s`（`%range_mod`）は `range_step_aseq` と同じ内部の配列と ArithmeticSequence を作る |
| **`builtinEnumTarget_aseqForm`**・**`builtinEnumTarget_rangeMod`** | 組み込みの表の `Enumerator#%aseq_form`・`Range#%range_mod` |
| `int_step_aseq`・`range_step_aseq`・`int_step_inf_aseq`・`int_step_kw_by_to` | 証明を直した（作った Enumerator に印を残す1段が増えた。主張は同じ） |
| `Specs.ArithSeq.tenfold_call` | `range_step_aseq` を `range_mod_aseq` にした（主張は同じ） |

## 主張の変更

凍結した主張は変えていない。`builtinEnumTarget_intStep`・`builtinEnumTarget_rangeStep` は、組み込みの表の `Integer#step`・
`Range#step` の既定値と本体が変わったのでそれに合わせた（表を写す補題）。`EnumrFree`（`enumrNextNames`）に
`Enumerator#%aseq_form` を足した。前提が強くなるが、具体的なメソッド表では今までどおり `rfl` で示せる（`Specs/*` の `*_free` は
場合を1つ足した）。

## 意味論の範囲

ArithmeticSequence の `inspect`（`by: nil` のキーワード引数を除く）、幅を省いたブロックなしの数の `Range#step`（以前は
ArgumentError で意味論の誤り）、`Range#%` の `inspect`、`Range#compact`、Array・Range・Hash のブロックつきの `to_set` が
意味論の中に入った。

## 信頼する基盤

`harness/ast.rb` が Range のリテラルの `r % s` を `step` ではなく内部の名前 `%range_mod` に読むようにした。
