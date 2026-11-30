import SpinelSem.Codegen
import SpinelSem.GenCodegen
import SpinelSem.Lift
import SpinelSem.RubyM

namespace SpinelSem.DSL

/-!
# コード生成器の正しさ（主張）

**主張は凍結扱い。** 変更するときは PR 説明に「定理の主張の変更」節を作り、人間の承認を待つ。

主張は `Prop` の定義として置き、証明ができたら
`theorem codegen_correct_cruby : CodegenCorrectCRuby` の形で示す
（証明の穴を置かずに、主張だけを先に固定するため）。

観測できる振る舞い（stdout と例外の有無）で述べる。差分テストのハーネスが比べるのと同じものなので、
証明と CRuby / Spinel の実行が同じ言葉でつながる。
fuel は「十分大きければいくつでも」とする（ハーネスは十分大きな fuel で動かす）。
-/

/-- 期待する実行結果: `denote` の値を1行出力して正常終了。 -/
def expected (v : Int) : RunResult := { stdout := toString v ++ "\n", error := none }

/-- **主要定理（CRuby モード）**: 整形式の DSL 関数から生成したプログラムを、CRuby モードの意味論で
評価すると、モデルの値を出力して正常終了する。 -/
def CodegenCorrectCRuby : Prop :=
  ∀ (f : RecFn) (n : Nat) (xs : List Int),
    f.WF → xs.length = f.params.length →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel (f.program n xs) = expected (f.denote n xs)

/-- **主要定理（Spinel モード）**: 入力と途中の値がすべて int64 に収まるなら、
Spinel モードの意味論でも同じ結果になる。 -/
def CodegenCorrectSpinel : Prop :=
  ∀ (f : RecFn) (n : Nat) (xs : List Int),
    f.WF → xs.length = f.params.length → f.InRange n xs →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .spinel fuel (f.program n xs) = expected (f.denote n xs)

/-! ## 一般の再帰関数（`GenFn`）の主張

上の2つ（`RecFn`）はそのまま残し、`GenFn` について同じ形の主張を足す。
下の3つ（`GenCodegenCorrectCRuby` / `GenCodegenCorrectSpinel` / `GenCodegenRangeErrorSpinel`）も
2026-11-29 に凍結した（docs/decisions/2026-11-29-freeze-gen-theorems.md）
（docs/decisions/2026-11-29-general-recursion-dsl.md）。
モデルが部分関数なので、「モデルが値 `v` を持つなら」（`f.Denotes xs v`）を前提に置く。 -/

/-- **主要定理（GenFn、CRuby モード）**: 整形式の `GenFn` のモデルが値 `v` を持つなら、生成したプログラムを
CRuby モードの意味論で評価すると、`v` を出力して正常終了する。 -/
def GenCodegenCorrectCRuby : Prop :=
  ∀ (f : GenFn) (xs : List Int) (v : Int),
    f.WF → xs.length = f.params.length → f.Denotes xs v →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel (f.program xs) = expected v

/-- **主要定理（GenFn、Spinel モード）**: さらに入力と途中の値がすべて int64 に収まるなら、
Spinel モードの意味論でも同じ結果になる。 -/
def GenCodegenCorrectSpinel : Prop :=
  ∀ (f : GenFn) (xs : List Int) (v : Int),
    f.WF → xs.length = f.params.length → f.Denotes xs v → f.InRange xs →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .spinel fuel (f.program xs) = expected v

/-- **範囲外の定理（GenFn、Spinel モード）**: CRuby モードのモデルが値を持つのに、途中の値が int64 に
収まらない（`InRange` でない）なら、Spinel モードの意味論では何も出力せずに `RangeError` で止まる。
入力と本体のリテラルは int64 に収まることを仮定する（収まらないリテラルは Spinel が Bignum にするので意味論の対象外）。 -/
def GenCodegenRangeErrorSpinel : Prop :=
  ∀ (f : GenFn) (xs : List Int) (v : Int),
    f.WF → xs.length = f.params.length → f.LitsInRange → (∀ x ∈ xs, inInt64 x = true) →
    f.Denotes xs v → ¬ f.InRange xs →
    ∃ N, ∀ fuel, N ≤ fuel → ∃ msg,
      runProgram .spinel fuel (f.program xs) = { stdout := "", error := some (.exc "RangeError" msg) }

/-! ## モードを引数にした統一版（GenFn）

上の3つ（`GenCodegenCorrectCRuby` / `GenCodegenCorrectSpinel` / `GenCodegenRangeErrorSpinel`）は
「出力先ごと」に分けた書き方だった。性質で言い直すと次の2つになる。
`f.InRangeIn m xs` は「モード `m` で範囲の制限に収まる」（CRuby は常に真、Spinel は `InRange`）。

1. `GenCodegenCorrect`: 範囲の制限に収まるなら、どのモードでもモデルの値になる
2. `GenCodegenExact`: さらに、収まらないときは RangeError で止まる（モードごとの結果が全入力で決まる）

上の3つはここから従う（主張は弱めていない。docs/decisions/2026-11-30-unify-gen-theorems.md）。 -/

/-- **統一版の主要定理（GenFn）**: 整形式の `GenFn` のモデルが値 `v` を持ち、モード `m` の範囲の制限に
収まるなら、生成したプログラムを `m` の意味論で評価すると、`v` を出力して正常終了する。 -/
def GenCodegenCorrect : Prop :=
  ∀ (f : GenFn) (xs : List Int) (v : Int) (m : IntMode),
    f.WF → xs.length = f.params.length → f.Denotes xs v → f.InRangeIn m xs →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (f.program xs) = expected v

/-- 何も出力せずに `RangeError` で止まった。メッセージは問わない（差分テストも正規化して比べる）。 -/
def IsRangeError (r : RunResult) : Prop :=
  r.stdout = "" ∧ ∃ msg, r.error = some (.exc "RangeError" msg)

/-- **統一版の境界の定理（GenFn）**: 入力と本体のリテラルが int64 に収まるとき、モード `m` の範囲の制限に
収まるならモデルの値、収まらないなら `RangeError`。CRuby モードは常に前者、Spinel モードは `InRange` で分かれる。 -/
def GenCodegenExact : Prop :=
  ∀ (f : GenFn) (xs : List Int) (v : Int) (m : IntMode),
    f.WF → xs.length = f.params.length → f.LitsInRange → (∀ x ∈ xs, inInt64 x = true) →
    f.Denotes xs v →
    ∃ N, ∀ fuel, N ≤ fuel →
      (f.InRangeIn m xs → runProgram m fuel (f.program xs) = expected v) ∧
      (¬ f.InRangeIn m xs → IsRangeError (runProgram m fuel (f.program xs)))

/-! ## モードを引数にした統一版（RecFn）

GenFn と同じ形。`f.InRangeIn m n xs` は CRuby で常に真、Spinel で `InRangeLazy`
（Ruby と同じ順で評価して途中の値が int64 に収まる）。`InRangeLazy` は上の `InRange` より弱いので、
`CodegenCorrectCRuby` / `CodegenCorrectSpinel` はここから従う（docs/decisions/2026-11-30-recfn-lazy-range.md）。 -/

/-- **統一版の主要定理（RecFn）**: 整形式の `RecFn` から生成したプログラムを、モード `m` の範囲の制限に
収まる入力で `m` の意味論で評価すると、モデルの値を出力して正常終了する。 -/
def CodegenCorrect : Prop :=
  ∀ (f : RecFn) (n : Nat) (xs : List Int) (m : IntMode),
    f.WF → xs.length = f.params.length → f.InRangeIn m n xs →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (f.program n xs) = expected (f.denote n xs)

/-- **統一版の境界の定理（RecFn）**: 入力と本体のリテラルが int64 に収まるとき、モード `m` の範囲の制限に
収まるならモデルの値、収まらないなら `RangeError`。CRuby モードは常に前者、Spinel モードは `InRangeLazy` で分かれる。 -/
def CodegenExact : Prop :=
  ∀ (f : RecFn) (n : Nat) (xs : List Int) (m : IntMode),
    f.WF → xs.length = f.params.length → f.LitsInRange →
    inInt64 n = true → (∀ x ∈ xs, inInt64 x = true) →
    ∃ N, ∀ fuel, N ≤ fuel →
      (f.InRangeIn m n xs → runProgram m fuel (f.program n xs) = expected (f.denote n xs)) ∧
      (¬ f.InRangeIn m n xs → IsRangeError (runProgram m fuel (f.program n xs)))

/-! ## Ruby から持ち上げた関数（BalasRuby 段階0）

上の主張はすべて「DSL の関数から生成したプログラム」について述べている。
次の2つは「Ruby で書いて Prism で読んだプログラム」（`lean/SpinelSem/FromRuby/*.lean`）について述べる。
持ち上げ（`Lift.lean`）が成功すれば、そのプログラムはある整形式の `GenFn` の生成結果と一致するので、
中身は `GenCodegenCorrect` の言い直し（docs/decisions/2026-11-30-ruby-lift.md）。
既存の主張は変えていない。この2本も 2026-11-30 に黒曜さんの承認で凍結した。 -/

/-- **持ち上げの定理（メソッド1つ）**: Ruby のメソッド定義 `d` が `GenFn` に持ち上がるなら、
`def d ...; puts d(xs)` をモード `m` の意味論で評価すると、モデルの値 `v` を出力して正常終了する。 -/
def LiftMethodCorrect : Prop :=
  ∀ (d : MethodDef) (f : GenFn) (xs : List Int) (v : Int) (m : IntMode),
    liftMethod d = some f → xs.length = f.params.length → f.Denotes xs v → f.InRangeIn m xs →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel [.defn d, .expr (.puts [.call d.name (xs.map Expr.int)])] = expected v

/-- **持ち上げの定理（プログラム全体）**: Ruby のプログラム `p` が「メソッド定義1つと、その呼び出しの `puts` の列」
として持ち上がるなら、呼び出しごとのモデルの値 `vs` を順に出力して正常終了する。 -/
def LiftProgramCorrect : Prop :=
  ∀ (p : Program) (f : GenFn) (calls : List (List Int)) (vs : List Int) (m : IntMode),
    liftProgram p = some (f, calls) →
    Forall2 (fun xs v => f.Denotes xs v ∧ f.InRangeIn m xs) calls vs →
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel p = expectedMany vs

end SpinelSem.DSL

namespace SpinelSem

/-! ## 翻訳の定理（BalasRuby 段階1）

上の主張はすべて「DSL の関数（または DSL に持ち上がる Ruby）」についてのもの。次の2つは、どんな Ruby の AST
（`Expr` / `Program`）についても、評価器 `eval` と、翻訳した Lean のコード `denote`（`RubyM.lean`）が
一致すると述べる（docs/decisions/2026-11-30-rubym.md）。人が仕様を証明するのは Lean のコードの方で、
この定理がそれを評価器（差分テストで CRuby / Spinel と突き合わせている意味論）の言葉に戻す。

fuel 切れは「評価器が式の入れ子ごとに数える fuel」と「Lean のコードが数える呼び出しの深さ・while の上限」で
意味が違うので、主張は fuel 切れでない結果について、「十分大きな fuel / 深さで」の形で述べる。 -/

/-- **翻訳の定理（式）**: fuel 切れでない結果 `r` について、十分大きな fuel の評価器の結果が `r` であることと、
十分大きな呼び出しの深さ・while の上限の Lean のコードの結果が `r` であることは同値。 -/
def DenoteCorrect : Prop :=
  ∀ (mode : IntMode) (ms : Methods) (e : Expr) (st : St) (r : Outcome Value),
    r.1 ≠ .error .outOfFuel →
    ((∃ N, ∀ fuel, N ≤ fuel → eval mode ms fuel e st = r) ↔
      (∃ N, ∀ k, N ≤ k → denote (table ms k) e { mode, fuel := k } st = r))

/-- **翻訳の定理（プログラム全体）**: fuel 切れで止まったのでない実行結果 `r` について、
十分大きな fuel の意味論 `runProgram` の結果が `r` であることと、十分大きな深さ・上限の Lean のコード
`runDenote` の結果が `r` であることは同値。 -/
def RunDenoteCorrect : Prop :=
  ∀ (mode : IntMode) (p : Program) (r : RunResult),
    r.error ≠ some .outOfFuel →
    ((∃ N, ∀ fuel, N ≤ fuel → runProgram mode fuel p = r) ↔
      (∃ N, ∀ k, N ≤ k → runDenote mode k p = r))

end SpinelSem
