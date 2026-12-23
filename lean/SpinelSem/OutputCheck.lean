import SpinelSem.StringLemmas
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.AuxLemma

/-!
# 全体の出力の定理を、軽いカーネルの計算で示す

全体の出力の定理（`program_output`）は、プログラムを評価器で計算した stdout が期待した文字列と等しいことをカーネルに計算させる。
stdout は書き出した文字列を順につないだもの（`St.stdout`）で、カーネルは文字列をつなぐたびに、それまでのバイトの並びをたどり直す。
期待した文字列のリテラルをバイトの並びに開くのも、長さの2乗の時間がかかる。出力が長いと、プログラムの計算より比べるほうが重かった。

ここでは、書き出した文字列を1つずつ、期待した文字の並びの先頭と比べる（`outputOk`）。かかる時間は出力の長さに比例する。
結果がモードによらないプログラムは、CRuby モードと Spinel モードを1回の計算で確かめる（`outputOk_all`）。
`run_output` は `decide +kernel` の代わりに使うタクティクで、同じ主張をこの計算で示す。確かめるのはカーネルなので、信頼する基盤は増えない
（docs/decisions/2026-12-23-output-check.md）。
-/

namespace SpinelSem

/-- 文字列のバイトの並び。 -/
def rawBytes (s : String) : List UInt8 := s.toByteArray.data.toList

/-- `r` の先頭が `l` なら、その残り。 -/
def dropBytes? : List UInt8 → List UInt8 → Option (List UInt8)
  | [], r => some r
  | a :: l, b :: r => bif a.toNat.beq b.toNat then dropBytes? l r else none
  | _ :: _, [] => none

/-- 文字列 `ss` を順につないだバイトの並びが、ちょうど `r` か。つないだ文字列は作らない。 -/
def outMatches : List String → List UInt8 → Bool
  | [], r => r.isEmpty
  | s :: ss, r => match dropBytes? (rawBytes s) r with
    | some r => outMatches ss r
    | none => false

theorem dropBytes?_eq : ∀ {l r t : List UInt8}, dropBytes? l r = some t → r = l ++ t
  | [], _, _, h => by simp only [dropBytes?, Option.some.injEq] at h; exact h
  | a :: l, b :: r, t, h => by
    rw [dropBytes?] at h
    cases hab : a.toNat.beq b.toNat with
    | false => rw [hab] at h; exact absurd h (by simp)
    | true => rw [hab] at h; rw [dropBytes?_eq (l := l) h, UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true hab)]; rfl
  | _ :: _, [], _, h => by simp [dropBytes?] at h

theorem rawBytes_append (a b : String) : rawBytes (a ++ b) = rawBytes a ++ rawBytes b := by
  simp [rawBytes]

theorem rawBytes_foldl : ∀ (ss : List String) (a : String), rawBytes (ss.foldl (· ++ ·) a) = rawBytes a ++ ss.flatMap rawBytes
  | [], a => by simp
  | s :: ss, a => by simp [rawBytes_foldl ss, rawBytes_append]

theorem outMatches_eq : ∀ {ss : List String} {r : List UInt8}, outMatches ss r = true → r = ss.flatMap rawBytes
  | [], r, h => by simpa [outMatches] using h
  | s :: ss, r, h => by
    rw [outMatches] at h
    split at h
    · next t ht => rw [dropBytes?_eq ht, outMatches_eq h]; simp
    · simp at h

theorem join_eq_of_outMatches {ss : List String} {cs : List Char} (h : outMatches ss (cs.flatMap String.utf8EncodeChar) = true) :
    String.join ss = String.ofList cs := by
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  have h1 := rawBytes_foldl ss ""
  rw [← outMatches_eq h] at h1
  rw [String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray]
  exact h1.trans (by simp [rawBytes])

/-- fuel `F` で計算した結果の stdout の文字が `cs`、止まった理由が `e` か。 -/
def outputOk (m : IntMode) (F : Nat) (p : Program) (cs : List Char) (e : Option Error) : Bool :=
  decide ((runProgram m F p).error = e) && !((p.hasBigLit && p.hasHandler) && decide (m = .spinel)) &&
    outMatches (runTop m F [] p { env := [], out := [] }).2.out.reverse (cs.flatMap String.utf8EncodeChar)

theorem output_of_outputOk {m : IntMode} {F : Nat} {p : Program} {cs : List Char} {e : Option Error}
    (h : outputOk m F p cs e = true) : (runProgram m F p).stdout = String.ofList cs ∧ (runProgram m F p).error = e := by
  simp only [outputOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨he, hs⟩, ho⟩ := h
  refine ⟨?_, he⟩
  rw [runProgram, RunResult.adjust, ite_eq_right (by rintro ⟨h2, h3, -, h1⟩; simp [h1, h2, h3] at hs)]
  rw [← join_eq_of_outMatches ho]
  simp only [runProgramRaw]
  split <;> next h => rw [h]; rfl

/-! ## 2つのモードを1回の計算で確かめる

結果がモードによらないプログラムでは、CRuby モードと Spinel モードで同じ計算を2回することになる。モードを変数のままにすると、
カーネルは自由変数のある式の自然数の計算を多倍長整数でしないので、計算が進まない。そこで、`outputOk` が偽になるモードがあればそれを選ぶ
閉じた項 `worstMode`（`Classical.epsilon`）で1回だけ計算する。カーネルは `worstMode` がどちらのモードかを決められないので、
計算が最後まで進めば、モードで分かれるところを1度も通っていない。`outputOk` が `worstMode` で真なら、どのモードでも真（`outputOk_all`）。 -/

/-- `outputOk` が偽になるモード（なければどちらか）。 -/
noncomputable def worstMode (F : Nat) (p : Program) (cs : List Char) (e : Option Error) : IntMode :=
  Classical.epsilon fun m => outputOk m F p cs e = false

theorem outputOk_all {F : Nat} {p : Program} {cs : List Char} {e : Option Error}
    (h : outputOk (worstMode F p cs e) F p cs e = true) (m : IntMode) : outputOk m F p cs e = true := by
  cases hm : outputOk m F p cs e with
  | true => rfl
  | false =>
    have hw : outputOk (worstMode F p cs e) F p cs e = false :=
      Classical.epsilon_spec (p := fun m => outputOk m F p cs e = false) ⟨m, hm⟩
    exact absurd (h.symm.trans hw) (by simp)

theorem outputOk_cases {F : Nat} {p : Program} {cs : List Char} {e : Option Error} (hc : outputOk .cruby F p cs e = true)
    (hs : outputOk .spinel F p cs e = true) : ∀ m, outputOk m F p cs e = true
  | .cruby => hc
  | .spinel => hs

open Lean Elab Tactic Meta in
/-- `(runProgram m F p).stdout = "..." ∧ (runProgram m F p).error = e` を、カーネルに `outputOk` を計算させて示す。
`decide +kernel` と同じことをするが、出力の文字列を1本につながずに比べるので、出力が長いときに速い。`m` が変数なら、
まず `worstMode` で1回だけ計算し、モードで分かれるところを通って計算が止まれば、モードごとに計算する。 -/
elab "run_output" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let fail {α} : TacticM α := throwError "run_output: この形の主張には使えない{indentExpr type}"
  let_expr And a b := type | fail
  let_expr Eq _ r s := a | fail
  let_expr Eq _ _ e := b | fail
  let .lit (.strVal s) := s.consumeMData | fail
  let_expr RunResult.stdout r := r | fail
  let_expr runProgram m F p := r | fail
  let cs := toExpr s.toList
  let compute (m : Lean.Expr) : MetaM Lean.Expr := do
    let ok ← mkEq (mkApp5 (mkConst ``outputOk) m F p cs e) (mkConst ``Bool.true)
    return mkConst (← withOptions (Elab.async.set · false) <| mkAuxLemma [] ok (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
  let h ← if m.isFVar then
      try
        pure (mkAppN (mkConst ``outputOk_all) #[F, p, cs, e, ← compute (mkApp4 (mkConst ``worstMode) F p cs e), m])
      catch _ =>
        pure (mkAppN (mkConst ``outputOk_cases)
          #[F, p, cs, e, ← compute (mkConst ``IntMode.cruby), ← compute (mkConst ``IntMode.spinel), m])
    else compute m
  goal.assign (mkAppN (mkConst ``output_of_outputOk) #[m, F, p, cs, e, h])
  replaceMainGoal []

end SpinelSem
