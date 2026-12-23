import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEachRev
import SpinelSem.HashEnumRevLemmas

/-!
# tests/programs/hash_each_rev.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEachRev.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEachRev.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEachRev.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEachRev

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_each_rev.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEachRev.program =
      { stdout := "5\n5\n-1\n-1\n10\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_each_rev.rb のメソッド表。 -/
def herMs : Methods := [HashEachRev.«hash_last_over»]

theorem herMs_free : EnumrFree herMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem herMs_nodef (f : String)
    (hf : f ∈ ["Hash#each", "Enumerator#reverse_each&", "Enumerator#%each_pack&"]) : NoDef herMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の `each` の Enumerator を `reverse_each` で後ろから回し、見つけたら `break` で抜ける

`hash_last_over(h, m)` は `h.each.reverse_each { |k, v| if v > m; r = k; break; end }` で、値が `m` を超える最後の組のキーを探す。
組の数を `L` とすると、`i` 回目（0 から）のブロックは組の配列 `[k, v]`（`L - 1 - i` 番目の組）を受ける（`hash_each_reverse_each_stopsE`。
組を集めるあいだだけ Hash の「動いている `each` の数」が書き換わるが、ブロックが受けるときには戻っている）。
不変条件は「`r` は -1 のままで、答えは位置 `L - i` より前の組だけを見た答えに等しい」。
-/

/-- 位置 `n` より前の組で、値が `m` を超える最後の組のキー。なければ -1。 -/
def lastOverKeyBelow (kvs : List (Int × Int)) (m : Int) : Nat → Int
  | 0 => -1
  | j + 1 => if (kvs.getD j (0, 0)).2 > m then (kvs.getD j (0, 0)).1 else lastOverKeyBelow kvs m j

/-- 値が `m` を超える最後の組のキー。なければ -1。 -/
def lastOverKey (kvs : List (Int × Int)) (m : Int) : Int := lastOverKeyBelow kvs m kvs.length

/-- **`hash_last_over` の仕様**: 番地 `pa` の Hash（組の列 `kvs`、キーも値も Integer）について、`hash_last_over(h, m)` は値が `m` を
超える最後の組のキーを返す（なければ -1）。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと（Spinel モードでは位置が
Integer に収まること）。 -/
theorem hash_last_over_call (k pa : Nat) (kvs : List (Int × Int)) (d : Value) (n : Nat) (m : Int) (c : Ctx) (st : St)
    (ha : hashGet st.heap pa = some (kvs.map (fun p => (.int p.1, .int p.2)), d, n)) (hfuel : kvs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ kvs.length < 9223372036854775807) :
    ∃ st', table herMs (k + 7) "hash_last_over" [.ref "Hash" pa, .int m] c st =
      (.ok (.int (lastOverKey kvs m)), st') ∧ st'.out = st.out := by
  let L := kvs.length
  let es : List (Value × Value) := kvs.map (fun p => (.int p.1, .int p.2))
  have hel : es.length = L := by simp [es, L]
  let T := table herMs (k + 6)
  have hb : ∃ S2, denote T HashEachRev.«hash_last_over».body c
        { st with env := ["h", "m"].zip [Value.ref "Hash" pa, .int m] } =
        (.ok (.int (lastOverKey kvs m)), S2) ∧ S2.out = st.out := by
    rw [HashEachRev.Code.«hash_last_over_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("m", Value.int m)]
    let Er : Int → Env := fun r => [("r", .int r), ("h", Value.ref "Hash" pa), ("m", Value.int m)]
    simp only [HashEachRev.Code.«hash_last_over», RubyM.bind_run]
    have hm1 : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
    simp only [lit_run hm1, bindO_ok, assign_run]
    have hEr0 : E0.set "r" (Value.int (-1)) = Er (-1) := by simp [Er, E0, Env.set]
    simp only [List.zip, List.zipWith]
    simp only [show ([("h", Value.ref "Hash" pa), ("m", Value.int m)] : Env) = E0 from rfl, hEr0]
    have hxs : (Er (-1)).lookup "h" = .ref "Hash" pa := by simp [Er, Env.lookup, List.lookup]
    simp only [var_run, hxs, bindO_ok]
    obtain ⟨fs1, heach, hf1, hrecv, hmeth⟩ := hash_each_enumr (ms := herMs) (k := k + 4) (a := pa) (c := c)
      (st := { st with env := Er (-1) }) herMs_free (herMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ L ∧ lastOverKey kvs m = lastOverKeyBelow kvs m (L - i) ∧
      s.out = st.out ∧ s.frames = Er (-1) :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧
      s.out = st.out ∧ s.frames = Er (lastOverKey kvs m) :: st.frames
    have hH1a : hashGet H1 pa = some (es, d, n) := hashGet_append_left ha
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_reverse_each_stopsE (W := fun _ => False) (k := k + 3) (b := n0) (a := pa)
      (L := H1.length) (h := H1) (herMs_nodef _ (by simp)) (herMs_nodef _ (by simp))
      (fun _ h => h.elim) (Nat.le_refl _) hf1 hrecv hmeth hH1a (by rw [hel]; exact hfuel) (by rw [hel]; exact hmode)
      Y { env := Er (-1), out := st.out, heap := H1, frames := Er (-1) :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, by simp [lastOverKey, L], rfl, rfl⟩
      (by
        intro i hil s v ⟨hiL, hlast, ho, hfr⟩ _ hR
        obtain ⟨hi, q, kv, hkv, rfl, -, hqg⟩ := hR
        rw [hel] at hil hi hkv
        have hj : L - 1 - i < kvs.length := by simp only [L] at hil ⊢; omega
        rw [List.getElem?_map, List.getElem?_eq_getElem hj] at hkv
        simp only [Option.map_some, Option.some.injEq] at hkv
        subst hkv
        have hgd : kvs.getD (L - 1 - i) (0, 0) = kvs[L - 1 - i] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        let Ex : Env := ((Er (-1)).set "k" (.int kvs[L - 1 - i].1)).set "v" (.int kvs[L - 1 - i].2)
        have hbind : bindParams (Er (-1)) ["k", "v"] (yieldArgs ["k", "v"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, hqg, bindParams, Ex]
        have hlk : Ex.lookup "k" = .int kvs[L - 1 - i].1 := by simp [Ex, Er, Env.set, Env.lookup, List.lookup]
        have hlv : Ex.lookup "v" = .int kvs[L - 1 - i].2 := by simp [Ex, Er, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Er, Env.set, Env.lookup, List.lookup]
        have hLi : L - i = (L - 1 - i) + 1 := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlv, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, bindO_ok]
        by_cases hgt : kvs[L - 1 - i].2 > m
        · -- 値が m を超える組を見つけた: r にキーを入れて break で抜ける
          have hans : lastOverKey kvs m = kvs[L - 1 - i].1 := by
            rw [hlast, hLi]; simp only [lastOverKeyBelow, hgd, hgt, ↓reduceIte]
          right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hlk, bindO_ok,
            assign_run, breakM_run, retToO_brk, handleO_brk]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, ho, ?_⟩⟩
          show restoreVars (Er (-1)) ["k", "v"] (Ex.set "r" _) :: st.frames = Er (lastOverKey kvs m) :: st.frames
          rw [hans]
          simp [restoreVars, Ex, Er, Env.set, List.filter, List.lookup]
        · left
          have hans : lastOverKey kvs m = lastOverKeyBelow kvs m (L - (i + 1)) := by
            rw [hlast, hLi, show L - (i + 1) = L - 1 - i by omega]; simp only [lastOverKeyBelow, hgd, hgt, ↓reduceIte]
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.pure_run,
            retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by omega, hans, ho, ?_⟩
          show restoreVars (Er (-1)) ["k", "v"] Ex :: st.frames = Er (-1) :: st.frames
          simp [restoreVars, Ex, Er, Env.set, List.filter, List.lookup])
    rw [hel] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLL, hlast, ho, hfr⟩ | ⟨e, rfl, rfl, ho, hfr⟩
    · -- 回し切った: r は -1 のまま
      have hcb := callBlockO_ok (st := ⟨Er (-1), st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Er (-1), frames := st.frames }, ?_, ho⟩
      have : lastOverKey kvs m = -1 := by rw [hlast, Nat.sub_self]; rfl
      simp [bindO, Er, Env.lookup, List.lookup, this]
    · -- break で抜けた: r は答え
      have hcb := callBlockO_brkOut (st := ⟨Er (-1), st.out, H1, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Er (lastOverKey kvs m), frames := st.frames }, ?_, ho⟩
      simp [bindO, Er, Env.lookup, List.lookup]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := HashEachRev.«hash_last_over») rfl rfl hb, ho⟩

end SpinelSem.Specs.HashEachRev
