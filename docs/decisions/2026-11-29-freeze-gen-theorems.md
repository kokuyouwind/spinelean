# 2026-11-29 GenFn の主要定理の凍結と、範囲外の定理

2026-11-29、黒曜さんの「当面おすすめで進められるところまで進めてもらっていい」を受けて、
`lean/SpinelSem/Correct.lean` の GenFn についての次の3つの主張を凍結した（RecFn の2つは凍結済み）。
変更するときは、これまでどおり PR 説明に「定理の主張の変更」節を作り、人間の承認を待つ。

- `GenCodegenCorrectCRuby`（証明: `gen_codegen_correct_cruby`、`GenProof.lean`）
- `GenCodegenCorrectSpinel`（証明: `gen_codegen_correct_spinel`、`GenProof.lean`）
- `GenCodegenRangeErrorSpinel`（証明: `gen_codegen_range_error_spinel`、`GenRangeError.lean`。この PR で追加）

前の2つの主張と理由は `2026-11-29-general-recursion-dsl.md`。

## 範囲外の定理

```lean
def GenCodegenRangeErrorSpinel : Prop :=
  ∀ (f : GenFn) (xs : List Int) (v : Int),
    f.WF → xs.length = f.params.length → f.LitsInRange → (∀ x ∈ xs, inInt64 x = true) →
    f.Denotes xs v → ¬ f.InRange xs →
    ∃ N, ∀ fuel, N ≤ fuel → ∃ msg,
      runProgram .spinel fuel (f.program xs) = { stdout := "", error := some (.exc "RangeError" msg) }
```

- 「CRuby モードのモデルが値を持つ（多倍長なら計算が終わる）のに、int64 の検査つきのモデルがどの深さでも値を持たない」
  なら、その差は int64 の検査の失敗だけから来る。評価器の Spinel モードでは同じ場所で
  `RangeError: integer overflow in <op>` が投げられる
- `f.Denotes xs v` を前提にするのは、0 での除算（ZeroDivisionError）と停止しない場合を除くため
- 入力と本体のリテラル（`f.LitsInRange`）が int64 に収まることを前提にするのは、
  Spinel が int64 を超えるリテラルを Bignum にし、意味論ではモデル外（`outOfModel`）にしているため
- メッセージ（`integer overflow in +` など）は主張に入れない。差分テストもメッセージを正規化して比べている
- 出力が空なのは、生成するプログラムが `puts f(...)` の1文で、`puts` の前に止まるから

この主張は CLAUDE.md の「CRuby と Spinel で一致する」を値の範囲で区切る方針の裏側にあたる:
範囲内なら一致（`GenCodegenCorrectSpinel`）、範囲外なら Spinel は RangeError（この定理）で、
CRuby との差は「意図的な仕様差（int64）」として説明できる。

## 系

- `fib_codegen_spinel_overflow : 93 ≤ n → n ≤ int64Max → 生成した fib は Spinel モードで出力なしの RangeError`
  （`fib_not_inRange`: Spinel モードのモデルの値は int64 に収まる（`denoteChecked_inInt64`）が、`fibSpec 93` は収まらない）
- 素朴な fib(93) は実際には実行に時間がかかりすぎて差分テストできない。差分テストでは pow2_63 / pow2_100 が
  この定理の前提を満たす例で、Spinel と Lean(spinel) がともに出力なしの RangeError になることを `gen_check.rb` で確かめる
