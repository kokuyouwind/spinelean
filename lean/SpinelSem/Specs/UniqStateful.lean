import SpinelSem.SpecSupport
import SpinelSem.FromRuby.UniqStateful
import SpinelSem.ShiftUniqLemmas

/-!
# tests/programs/uniq_stateful.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`UniqStateful.Code.<メソッド名>`）と、
それが評価器と一致すること（`UniqStateful.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/UniqStateful.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.UniqStateful

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/uniq_stateful.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel UniqStateful.program =
      { stdout := "[[4, 2, 9], 6]\n[[1], 2]\n[[], 0]\n[10, 40, 70]\n[1, 2]\nkey 3\nkey 3\nkey 2\nkey 2\nkey 3\n[3, 2]\n[[\"a\", \"bb\", \"eee\"], [1, 2, 1, 2, 3]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階88: 状態を変えるブロックを渡す `uniq`

`batch_heads(xs, k)` のブロック `{ |x| i += 1; (i - 1) / k }` は、呼び出し元の変数 `i`（`frames` の先頭）を書き換え、
キーは要素ではなく呼ばれた回数で決まる。一般の仕様 `arr_uniq_blk_inv` に、不変条件「`i` 番目を渡す前は `frames` の先頭の
`i` が `i`」を渡す。
-/

/-- uniq_stateful.rb のメソッド表。 -/
def usMs : Methods := [UniqStateful.«uniq_mod_count», UniqStateful.«batch_heads», UniqStateful.«uniq_abs_logged»,
  UniqStateful.«uniq_seen»]

theorem usMs_uniq : NoDef usMs "Array#uniq&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- `batch_heads` のブロックの本体。 -/
def batchBody : RubyM Value := do
  let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
  binop .div (← binop .sub (← var "i") (← lit 1)) (← var "k")

/-- `batch_heads` のブロック `{ |x| i += 1; (i - 1) / k }` の1回: 呼び出し元の変数（`frames` の先頭）の `i` を1つ増やし、
増やす前の `i` を `k` で割った商を返す。 -/
theorem batch_blk_step (c : Ctx) {s : St} {E : Env} {F : List Env} {j kk : Nat} (x : Value)
    (hF : s.frames = E :: F) (hi : List.lookup "i" E = some (.int j)) (hk : List.lookup "k" E = some (.int kk))
    (hx : List.lookup "x" E = none) (hkk : 0 < kk) (hfit : Fits c.mode ((j : Int) + 1)) :
    ∃ E', yieldBlkO ["x"] ["x"] (batchBody c) [x] s =
      (.ok (.int ((j / kk : Nat) : Int)), { s with frames := E' :: F }) ∧
      List.lookup "i" E' = some (.int ((j : Int) + 1)) ∧ List.lookup "k" E' = some (.int kk) ∧
      List.lookup "x" E' = none := by
  have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
  have hj : Fits c.mode (j : Int) := fits_nat_le hfit (by omega)
  let B : Env := E.set "x" x
  have hiB : List.lookup "i" B = some (.int j) := by simp only [B]; rw [lookup_set_ne _ _ (by decide), hi]
  refine ⟨restoreVars E ["x"] ((B.set "i" (.int ((j : Int) + 1)))), ?_, ?_, ?_, ?_⟩
  · have hiB' : (E.set "x" x).lookup "i" = .int j := Env.lookup_of_lookup hiB
    have hkB : ((E.set "x" x).set "i" (.int ((j : Int) + 1))).lookup "k" = .int kk := by
      apply Env.lookup_of_lookup; rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hk]
    have hsub : evalBinOp c.mode .sub (.int ((j : Int) + 1)) (.int 1) = .ok (.int j) := by
      rw [evalBinOp_sub (by simpa using hj)]; simp
    rw [yieldBlkO_cons hF]
    simp [batchBody, bindParams, yieldArgs_one, RubyM.bind_run, var_run, lit_run h1, bindO_ok, binop, binopO, liftE,
      assign_run, handleO, hiB', evalBinOp_add hfit, Env.lookup_set_self, hsub, hkB,
      evalBinOp_div_nat j kk (by omega) hj, retToO, excO]
    rfl
  · rw [restoreVars_lookup_notin _ (by decide), lookup_set_self]
  · rw [restoreVars_lookup_notin _ (by decide), lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hk]
  · exact restoreVars_lookup_none _ hx _ (.inr (by simp))

/-- **`batch_heads` の仕様**: 要素が2つ以上の配列 `xs`（中身は何でもよい）と正の Integer `kk` について、`batch_heads(xs, kk)`
（`i = 0; xs.uniq { |x| i += 1; (i - 1) / kk }`）は、`j` 番目の要素のキーを `j / kk` とした `uniqKeysL` の新しい配列を返す
（`kk` 個ずつの組の先頭だけが残る）。出力は変えず、ヒープは末尾が伸びるだけ。前提は、要素の数が繰り返しの上限より小さいこと
（Spinel モードでは数が Integer に収まること）。 -/
theorem batch_heads_call (k pa kk : Nat) (xs : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some xs) (hkk : 0 < kk) (h2 : 2 ≤ xs.length) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) :
    ∃ st', table usMs (k + 2) "batch_heads" [.ref "Array" pa, .int kk] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧ (∃ t, st'.heap = st.heap ++ t) ∧
      arrGet st'.heap (st.heap.length + 1) =
        some (uniqKeysL xs ((List.range xs.length).map fun j => Value.int ((j / kk : Nat) : Int))) := by
  have hz0 : Fits c.mode 0 := fits_zero' _
  have hfb : enumFallback "Array" "uniq" true = true := by decide
  have hb : ∃ S2, denote (table usMs (k + 1)) UniqStateful.«batch_heads».body c
      { st with env := ["xs", "k"].zip [Value.ref "Array" pa, .int kk] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧ (∃ t, S2.heap = st.heap ++ t) ∧
      arrGet S2.heap (st.heap.length + 1) =
        some (uniqKeysL xs ((List.range xs.length).map fun j => Value.int ((j / kk : Nat) : Int))) := by
    rw [UniqStateful.Code.«batch_heads_eq»]
    simp only [UniqStateful.Code.«batch_heads», RubyM.bind_run, var_run, bindO_ok, lit_run hz0, assign_run]
    simp [sendBlock, blockDispatchO, hfb, Env.lookup, Env.set, List.lookup]
    simp only [blockM]
    let E0 : Env := [("i", .int 0), ("xs", .ref "Array" pa), ("k", .int kk)]
    let S0 : St := ⟨E0, st.out, st.heap, st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] (batchBody c)) }
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "i" E = some (.int i) ∧ List.lookup "k" E = some (.int kk) ∧ List.lookup "x" E = none
    let ks : List Value := (List.range xs.length).map fun j => Value.int ((j / kk : Nat) : Int)
    obtain ⟨s', hrun, -, hu, hag, ho, E, hF, -⟩ := arr_uniq_blk_inv (ms := usMs) (k := k) (c := c')
      (st := { S0 with frames := E0 :: st.frames }) (W := fun _ => False) (J := J) (ks := ks) usMs_uniq rfl ha hfuel h2
      (by simp [ks]) (by intro v hv; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv; rfl) (fun _ h => h.elim)
      (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ h _ => h) ⟨rfl, E0, rfl, rfl, rfl, rfl⟩ (by
        intro i hi s ⟨ho, E, hF, hiE, hk, hx⟩ _
        have hfit : Fits c.mode ((i : Int) + 1) := fits_of_or (hm.imp id (fun h => ⟨by omega, by omega⟩))
        obtain ⟨E', hy, hi', hk', hx'⟩ := batch_blk_step c xs[i] hF hiE hk hx hkk hfit
        refine ⟨{ s with frames := E' :: st.frames }, ?_, rfl, HeapUpd.refl _ _, ho, E', rfl, by simpa using hi', hk', hx'⟩
        simpa [ks] using hy)
    have hcb := callBlockO_ok (st := S0) hrun hF
    obtain ⟨t, ht⟩ := heapUpd_false_iff.1 hu
    refine ⟨{ s' with env := E, frames := st.frames }, ?_, ho, ⟨t, ht⟩, hag⟩
    erw [hcb]
  obtain ⟨S2, hb, ho, hh, hag⟩ := hb
  exact ⟨_, table_call (m := UniqStateful.«batch_heads») rfl rfl hb, ho, hh, hag⟩

end SpinelSem.Specs.UniqStateful
