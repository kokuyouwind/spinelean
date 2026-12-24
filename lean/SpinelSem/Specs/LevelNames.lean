import SpinelSem.SpecSupport
import SpinelSem.FromRuby.LevelNames
import SpinelSem.ObjectLemmas

/-!
# tests/programs/level_names.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`LevelNames.Code.<メソッド名>`）と、
それが評価器と一致すること（`LevelNames.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/LevelNames.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.LevelNames

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/level_names.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel LevelNames.program =
      { stdout := ":low\n3\n:peak\nnil\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- モジュールの表 `@names` の中身が `xs`。`@x` は、配列に入れてグローバル変数に置いたものとして読む（`b` がその配列、`a` が表の番地）。 -/
structure Names (h : Heap) (b a : Nat) (xs : List Value) : Prop where
  cell : constGet h "$__sr_si_LevelNames_names" = some (.ref "Array" b)
  table : arrGet h b = some [.ref "Array" a]
  names : arrGet h a = some xs
  apart : a ≠ b

/-- 配列の中身を書き換えても、定数の値は変わらない。 -/
theorem constGet_set_arr (zs : List Value) (x : String) : ∀ (h : Heap) (a : Nat) (ks : List Value), arrGet h a = some ks →
    constGet (h.set a (.arr zs)) x = constGet h x
  | [], _, _, _ => rfl
  | o :: h, 0, ks, ha => by cases o <;> simp_all [arrGet, constGet]
  | o :: h, a + 1, ks, ha => by
    have ih := constGet_set_arr zs x h a ks (by simpa [arrGet] using ha)
    cases o <;> simp [constGet, ih]

/-- 表の配列の中身を `ys` にすると、`@names` の中身は `ys`。 -/
theorem Names.set {h : Heap} {b a : Nat} {xs : List Value} (hn : Names h b a xs) (ys : List Value) : Names (h.set a (.arr ys)) b a ys where
  cell := (constGet_set_arr _ _ _ _ _ hn.names).trans hn.cell
  table := by
    have := hn.table
    simp only [arrGet, List.getElem?_set_ne hn.apart] at this ⊢
    exact this
  names := by
    refine arrGet_set_self (Nat.lt_of_not_le fun hl => ?_) _
    have := hn.names
    simp [arrGet, List.getElem?_eq_none hl] at this
  apart := hn.apart

open LevelNames in
/-- 関数の表に `register` と `name_of` がある。 -/
structure Defs (ms : Methods) : Prop where
  register : ms.find? "LevelNames.register" = some
    { name := "LevelNames.register", params := ["name"], body := LevelNames.LevelNames.«self.register».body }
  name_of : ms.find? "LevelNames.name_of" = some
    { name := "LevelNames.name_of", params := ["level"], body := LevelNames.LevelNames.«self.name_of».body }

/-- **register の仕様**: `register(name)` は `@names` の末尾に `name` を足し、その番号（前に登録した数）を返す。ほかは何も変えない。
前提: Spinel モードでは、登録した数が int64 に収まること。 -/
theorem register_call {ms : Methods} (hd : Defs ms) (i b a : Nat) (xs : List Value) (name : Value) (c : Ctx) (st : St)
    (hn : Names st.heap b a xs) (hm : Fits c.mode (xs.length + 1 - 1)) :
    table ms (i + 1) "LevelNames.register" [name] c st = (.ok (.int xs.length), st.setHeap a (.arr (xs ++ [name]))) := by
  let S : St := { st with env := [("name", name)] }
  let T : St := S.setHeap a (.arr (xs ++ [name]))
  have h2 := hn.set (xs ++ [name])
  rw [table_call (st2 := T) hd.register rfl ?_]
  · rfl
  rw [LevelNames.Code.LevelNames.«self.register_eq»]
  have hc := hn.cell; have ht := hn.table; have hx := hn.names
  have hc' := h2.cell; have ht' := h2.table; have hx' := h2.names
  have hs := evalBinOp_sub hm
  simp [LevelNames.Code.LevelNames.«self.register», S, T, rubym, constM, constO, hc, ht, hx, hc', ht', hx', Env.lookup_cons, dispatch_array, arraySendO,
    arrIndex, normIndex, St.setHeap] at hs ⊢
  simp [hs, liftE]

/-- **name_of の仕様**: `name_of(level)` は、`level` 番目に登録した名前を返す（Ruby の配列の添字と同じ。範囲の外なら nil）。何も変えない。 -/
theorem name_of_call {ms : Methods} (hd : Defs ms) (i b a : Nat) (xs : List Value) (level : Int) (c : Ctx) (st : St)
    (hn : Names st.heap b a xs) :
    table ms (i + 1) "LevelNames.name_of" [.int level] c st = (.ok (arrIndex xs level), st) := by
  let S : St := { st with env := [("level", .int level)] }
  rw [table_call (st2 := S) hd.name_of rfl ?_ rfl]
  rw [LevelNames.Code.LevelNames.«self.name_of_eq»]
  have hc := hn.cell; have ht := hn.table; have hx := hn.names
  have h0 : arrIndex [Value.ref "Array" a] 0 = .ref "Array" a := by simp [arrIndex, normIndex]
  simp [LevelNames.Code.LevelNames.«self.name_of», S, rubym, constM, constO, hc, ht, hx, h0, Env.lookup_cons, dispatch_array, arraySendO]

/-- **登録した番号で引ける**: `register(name)` が返した番号を `name_of` に渡すと、`name` が返る。 -/
theorem register_then_name_of {ms : Methods} (hd : Defs ms) (i b a : Nat) (xs : List Value) (name : Value) (c : Ctx) (st : St)
    (hn : Names st.heap b a xs) (hm : Fits c.mode (xs.length + 1 - 1)) :
    ∃ n st', table ms (i + 1) "LevelNames.register" [name] c st = (.ok (.int n), st') ∧
      table ms (i + 1) "LevelNames.name_of" [.int n] c st' = (.ok name, st') := by
  refine ⟨_, _, register_call hd i b a xs name c st hn hm, ?_⟩
  rw [name_of_call hd i b a _ _ c _ (hn.set (xs ++ [name]))]
  have : normIndex (xs.length + 1) (xs.length : Int) = xs.length := by simp [normIndex]; omega
  simp [arrIndex, this]
  omega

/-- **本体の文の仕様**: 本体の `register(:low)`・`register(:mid)` は `__sr_2` という関数として読む。それを動かすと、`@names` の末尾に
`:low` と `:mid` がこの順に足される。 -/
theorem body_call {ms : Methods} (hd : Defs ms) (hb : ms.find? "LevelNames.__sr_2" = some
      { name := "LevelNames.__sr_2", params := [], body := LevelNames.LevelNames.«self.__sr_2».body })
    (i b a : Nat) (xs : List Value) (c : Ctx) (st : St) (hn : Names st.heap b a xs)
    (h1 : Fits c.mode (xs.length + 1 - 1)) (h2 : Fits c.mode (xs.length + 1 + 1 - 1)) :
    ∃ v st', table ms (i + 2) "LevelNames.__sr_2" [] c st = (.ok v, st') ∧ Names st'.heap b a (xs ++ [.sym "low", .sym "mid"]) ∧ st'.out = st.out := by
  let S : St := { st with env := [] }
  let T : St := S.setHeap a (.arr (xs ++ [.sym "low"]))
  let U : St := T.setHeap a (.arr (xs ++ [.sym "low"] ++ [.sym "mid"]))
  have hT : Names T.heap b a (xs ++ [.sym "low"]) := hn.set _
  have hU : Names U.heap b a (xs ++ [.sym "low"] ++ [.sym "mid"]) := hT.set _
  have r1 : table ms (i + 1) "LevelNames.register" [.sym "low"] c S = (.ok (.int xs.length), T) := register_call hd i b a xs _ c S hn h1
  have r2 := register_call hd i b a _ (.sym "mid") c T hT (by simpa using h2)
  refine ⟨.int (xs ++ [Value.sym "low"]).length, { U with env := st.env }, table_call (st2 := U) hb rfl ?_, by simpa using hU, rfl⟩
  rw [LevelNames.Code.LevelNames.«self.__sr_2_eq»]
  show LevelNames.Code.LevelNames.«self.__sr_2» (table ms (i + 1)) c S = _
  simp [LevelNames.Code.LevelNames.«self.__sr_2», rubym, symLit, r1]
  simpa [U] using r2

end SpinelSem.Specs.LevelNames
