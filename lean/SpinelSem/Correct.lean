import SpinelSem.Codegen
import SpinelSem.GenCodegen

namespace SpinelSem.DSL

/-!
# 生成器の正しさ（主張）

主張は `Prop` の定義として置き、証明ができたら
`theorem gen_codegen_correct : GenCodegenCorrect` の形で示す
（証明の穴を置かずに、主張だけを先に固定するため）。

**主張の変更のルール**（CLAUDE.md）: 主張を弱める変更（前提を増やす・結論を減らす・定義を狭める）は
PR 説明に「定理の主張の変更」節を作って人間の承認を待つ。一般化・強化（弱めない変更）は PR 説明で報告するだけでよい。

観測できる振る舞い（stdout と例外の有無）で述べる。差分テストのハーネスが比べるのと同じものなので、
証明と CRuby / Spinel の実行が同じ言葉でつながる。
fuel は「十分大きければいくつでも」とする（ハーネスは十分大きな fuel で動かす）。

主張は出力先（CRuby / Spinel）ごとではなく、性質ごとに分ける（docs/decisions/2026-11-30-theorems-by-property.md）。

1. **一般の正しさ**（`CodegenCorrect` / `GenCodegenCorrect`）: モード `m` を引数に取り、
   値がそのモードの範囲に収まる（`InRangeM m`。CRuby は常に真、Spinel は途中の値がすべて int64）なら、
   生成したプログラムはモデルの値を出力して正常終了する。
2. **範囲の境界**（`GenCodegenOutOfRange`）: 範囲に収まらないとき、CRuby はモデルの値を出力して正常終了し、
   Spinel は何も出力せずに `RangeError` で止まる。1 と 2 で、Spinel モードの結果が全入力で決まる。

出力先ごとの以前の主張（`CodegenCorrectCRuby` など5本）は、これらの系として残す。
-/

/-- 期待する実行結果: `denote` の値を1行出力して正常終了。 -/
def expected (v : Int) : RunResult := { stdout := toString v ++ "\n", error := none }

/-! ## モードごとの範囲の前提 -/

/-- `RecFn` の範囲の前提: CRuby モード（多倍長）では常に真、Spinel モードでは `RecFn.InRange`。 -/
def RecFn.InRangeM (f : RecFn) : SpinelSem.IntMode → Nat → List Int → Prop
  | .cruby, _, _ => True
  | .spinel, n, xs => f.InRange n xs

/-- `GenFn` の範囲の前提: CRuby モード（多倍長）では常に真、Spinel モードでは `GenFn.InRange`。 -/
def GenFn.InRangeM (f : GenFn) : SpinelSem.IntMode → List Int → Prop
  | .cruby, _ => True
  | .spinel, xs => f.InRange xs

/-! ## 主要定理: 一般の正しさ -/

/-- **一般の正しさ（RecFn）**: よい形の `RecFn` から生成したプログラムを、モード `m` の意味論で評価すると、
値がそのモードの範囲に収まる限り、モデルの値を出力して正常終了する。 -/
def CodegenCorrect : Prop :=
  ∀ (m : SpinelSem.IntMode) (f : RecFn) (n : Nat) (xs : List Int),
    f.WF → xs.length = f.params.length → f.InRangeM m n xs →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (f.program n xs) = expected (f.denote n xs)

/-- **一般の正しさ（GenFn）**: よい形の `GenFn` のモデルが値 `v` を持つなら、生成したプログラムを
モード `m` の意味論で評価すると、値がそのモードの範囲に収まる限り、`v` を出力して正常終了する。 -/
def GenCodegenCorrect : Prop :=
  ∀ (m : SpinelSem.IntMode) (f : GenFn) (xs : List Int) (v : Int),
    f.WF → xs.length = f.params.length → f.Denotes xs v → f.InRangeM m xs →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (f.program xs) = expected v

/-! ## 主要定理: 範囲の境界 -/

/-- **範囲の境界（GenFn）**: モデルが値 `v` を持つのに、途中の値が int64 に収まらない（`InRange` でない）なら、
CRuby モードでは `v` を出力して正常終了し、Spinel モードでは何も出力せずに `RangeError` で止まる。
入力と本体のリテラルは int64 に収まることを仮定する（収まらないリテラルは Spinel が Bignum にするのでモデル外）。

`GenCodegenCorrect` と合わせると、この前提のもとで Spinel モードの結果は `InRange` かどうかだけで決まる。
`RecFn` には同じ形の定理を置かない: `RecFn` のモデルは再帰呼び出しを先に（正格に）計算するので、
Ruby が評価しない分岐の再帰で int64 を超えても `InRange` が偽になり、主張が成り立たない
（docs/decisions/2026-11-30-theorems-by-property.md の反例）。 -/
def GenCodegenOutOfRange : Prop :=
  ∀ (f : GenFn) (xs : List Int) (v : Int),
    f.WF → xs.length = f.params.length → f.LitsInRange → (∀ x ∈ xs, inInt64 x = true) →
    f.Denotes xs v → ¬ f.InRange xs →
    (∃ N, ∀ fuel, N ≤ fuel → runProgram .cruby fuel (f.program xs) = expected v) ∧
    (∃ N, ∀ fuel, N ≤ fuel → ∃ msg,
      runProgram .spinel fuel (f.program xs) = { stdout := "", error := some (.exc "RangeError" msg) })

/-! ## 出力先ごとの主張（上の系）

2026-11-29 に凍結した、出力先ごとの主張。消さず弱めず、上の主要定理の系として証明する。 -/

/-- **系（CRuby モード）**: よい形の DSL 関数から生成したプログラムを、CRuby モードの意味論で
評価すると、モデルの値を出力して正常終了する。 -/
def CodegenCorrectCRuby : Prop :=
  ∀ (f : RecFn) (n : Nat) (xs : List Int),
    f.WF → xs.length = f.params.length →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel (f.program n xs) = expected (f.denote n xs)

/-- **系（Spinel モード）**: 入力と途中の値がすべて int64 に収まるなら、
Spinel モードの意味論でも同じ結果になる。 -/
def CodegenCorrectSpinel : Prop :=
  ∀ (f : RecFn) (n : Nat) (xs : List Int),
    f.WF → xs.length = f.params.length → f.InRange n xs →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .spinel fuel (f.program n xs) = expected (f.denote n xs)

/-! `GenFn`（docs/decisions/2026-11-29-general-recursion-dsl.md、2026-11-29-freeze-gen-theorems.md）。
モデルが部分関数なので、「モデルが値 `v` を持つなら」（`f.Denotes xs v`）を前提に置く。 -/

/-- **系（GenFn、CRuby モード）**: よい形の `GenFn` のモデルが値 `v` を持つなら、生成したプログラムを
CRuby モードの意味論で評価すると、`v` を出力して正常終了する。 -/
def GenCodegenCorrectCRuby : Prop :=
  ∀ (f : GenFn) (xs : List Int) (v : Int),
    f.WF → xs.length = f.params.length → f.Denotes xs v →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel (f.program xs) = expected v

/-- **系（GenFn、Spinel モード）**: さらに入力と途中の値がすべて int64 に収まるなら、
Spinel モードの意味論でも同じ結果になる。 -/
def GenCodegenCorrectSpinel : Prop :=
  ∀ (f : GenFn) (xs : List Int) (v : Int),
    f.WF → xs.length = f.params.length → f.Denotes xs v → f.InRange xs →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .spinel fuel (f.program xs) = expected v

/-- **系（範囲外、GenFn、Spinel モード）**: CRuby モードのモデルが値を持つのに、途中の値が int64 に
収まらない（`InRange` でない）なら、Spinel モードの意味論では何も出力せずに `RangeError` で止まる。
入力と本体のリテラルは int64 に収まることを仮定する（収まらないリテラルは Spinel が Bignum にするのでモデル外）。 -/
def GenCodegenRangeErrorSpinel : Prop :=
  ∀ (f : GenFn) (xs : List Int) (v : Int),
    f.WF → xs.length = f.params.length → f.LitsInRange → (∀ x ∈ xs, inInt64 x = true) →
    f.Denotes xs v → ¬ f.InRange xs →
    ∃ N, ∀ fuel, N ≤ fuel → ∃ msg,
      runProgram .spinel fuel (f.program xs) = { stdout := "", error := some (.exc "RangeError" msg) }

end SpinelSem.DSL
