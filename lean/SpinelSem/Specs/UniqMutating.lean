import SpinelSem.SpecSupport
import SpinelSem.FromRuby.UniqMutating
import SpinelSem.ShiftUniqLemmas

/-!
# tests/programs/uniq_mutating.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`UniqMutating.Code.<メソッド名>`）と、
それが評価器と一致すること（`UniqMutating.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/UniqMutating.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.UniqMutating

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/uniq_mutating.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel UniqMutating.program =
      { stdout := "[1, 2, 3]\n[1, 2]\n[4]\n[4, 4]\n[7]\n[[1, 3, 30], [1, 8, 3, 10, 80, 30]]\n[[20, 30], [20, 30]]\n[[3, 2], [5, 3]]\n[[1, 3], [1, 3, 3]]\n[[5, 7], [5, 7, 5, 7]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階90: 元の配列を書き換えるブロックを渡す `uniq`

`uniq_pop_half(xs)` のブロック `{ |x| xs.pop; x }` は、`uniq` が読んでいる配列そのものの末尾を取り除く。`uniq` は毎回いまの長さを
読み直すので、`i` 番目を読む前の配列は前から `n - i` 個（`n` ははじめの長さ）で、`i < n - i` のあいだだけ続く。
一般の仕様 `arr_uniq_blk_mut_inv` に、読む要素の列 `xs.take ((n + 1) / 2)` と、不変条件「`i` 番目を渡す前は、配列が `xs.take (n - i)`」を渡す。
-/

/-- uniq_mutating.rb のメソッド表。 -/
def umMs : Methods := [UniqMutating.«uniq_pop_half», UniqMutating.«uniq_grow», UniqMutating.«uniq_shift»,
  UniqMutating.«uniq_overwrite»]

theorem umMs_uniq : NoDef umMs "Array#uniq&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- `uniq_pop_half` のブロックの本体。 -/
def popBody (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "xs") "pop" []
  var "x"

/-- `uniq_pop_half` のブロック `{ |x| xs.pop; x }` の1回: 呼び出し元の変数 `xs` の配列（空でない）の末尾を取り除き、受けた要素を返す。 -/
theorem pop_blk_step (call : Callee) (c : Ctx) {s : St} {E : Env} {F : List Env} {pa : Nat} {ys : List Value} {v : Value}
    (x : Value) (hF : s.frames = E :: F) (hxs : List.lookup "xs" E = some (.ref "Array" pa)) (hx : List.lookup "x" E = none)
    (ha : arrGet s.heap pa = some (ys ++ [v])) :
    ∃ E', yieldBlkO ["x"] ["x"] (popBody call c) [x] s =
      (.ok x, { s with heap := s.heap.set pa (.arr ys), frames := E' :: F }) ∧
      List.lookup "xs" E' = some (.ref "Array" pa) ∧ List.lookup "x" E' = none := by
  refine ⟨restoreVars E ["x"] (E.set "x" x), ?_, ?_, ?_⟩
  · have hxsB : (E.set "x" x).lookup "xs" = .ref "Array" pa := by
      apply Env.lookup_of_lookup; rw [lookup_set_ne _ _ (by decide), hxs]
    have hxB : (E.set "x" x).lookup "x" = x := Env.lookup_of_lookup (lookup_set_self _ _ _)
    rw [yieldBlkO_cons hF]
    simp [popBody, bindParams, yieldArgs_one, RubyM.bind_run, var_run, bindO_ok, dispatch, dispatchO, enumFallback,
      builtinEnumPlainNames, hxsB, hxB, arraySendO, ha, handleO, retToO, excO]
    rfl
  · rw [restoreVars_lookup_notin _ (by decide), lookup_set_ne _ _ (by decide), hxs]
  · exact restoreVars_lookup_none _ hx _ (.inr (by simp))

/-- **`uniq_pop_half` の仕様**: 要素が2つ以上で、どの要素も Hash のキーにできる値（`hashKeyOk`: Integer・String・Symbol・nil・true・false）
の配列 `xs`（長さ `n`）について、`uniq_pop_half(xs)`（`xs.uniq { |x| xs.pop; x }`）は、前から `(n + 1) / 2` 個（半分の切り上げ）の
はじめて出た要素だけを残した列 `uniqL` の新しい配列を返し、元の配列には前から `n / 2` 個（半分の切り捨て）が残る。出力は変えない。
前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem uniq_pop_half_call (k pa : Nat) (xs : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some xs) (h2 : 2 ≤ xs.length) (hkey : ∀ v ∈ xs, hashKeyOk v = true)
    (hfuel : xs.length < c.fuel) :
    ∃ st', table umMs (k + 2) "uniq_pop_half" [.ref "Array" pa] c st =
      (.ok (.ref "Array" (st.heap.length + 1)), st') ∧ st'.out = st.out ∧
      arrGet st'.heap (st.heap.length + 1) = some (uniqL (xs.take ((xs.length + 1) / 2))) ∧
      arrGet st'.heap pa = some (xs.take (xs.length / 2)) := by
  have hfb : enumFallback "Array" "uniq" true = true := by decide
  have hpa : pa < st.heap.length := arrGet_lt ha
  let n := xs.length
  let m := (n + 1) / 2
  have hb : ∃ S2, denote (table umMs (k + 1)) UniqMutating.«uniq_pop_half».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (.ref "Array" (st.heap.length + 1)), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap (st.heap.length + 1) = some (uniqL (xs.take m)) ∧ arrGet S2.heap pa = some (xs.take (n / 2)) := by
    rw [UniqMutating.Code.«uniq_pop_half_eq»]
    simp only [UniqMutating.Code.«uniq_pop_half», RubyM.bind_run, var_run, bindO_ok]
    simp [sendBlock, blockDispatchO, hfb, Env.lookup]
    simp only [blockM]
    let E0 : Env := [("xs", .ref "Array" pa)]
    let S0 : St := ⟨E0, st.out, st.heap, st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] (popBody (table umMs (k + 1)) c)) }
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ arrGet s.heap pa = some (xs.take (n - i)) ∧
      ∃ E, s.frames = E :: st.frames ∧ List.lookup "xs" E = some (.ref "Array" pa) ∧ List.lookup "x" E = none
    have hm : (xs.take m).length = m := by simp [m, n]; omega
    obtain ⟨s', hrun, -, -, hag, hJ⟩ := arr_uniq_blk_mut_inv (ms := umMs) (k := k) (c := c')
      (st := { S0 with frames := E0 :: st.frames }) (W := fun j => j = pa) (J := J) (xs0 := xs) (xs := xs.take m)
      (ks := xs.take m) umMs_uniq rfl ha h2 (by rw [hm]; simp [c', m, n]; omega) rfl
      (fun v hv => hashKeyLike_of_ok (hkey v (List.mem_of_mem_take hv)))
      (by rw [List.countP_eq_zero.2 (fun v hv => by simp [isNaNKey_of_ok (hkey v (List.mem_of_mem_take hv))])]; omega)
      (fun j hj => by subst hj; exact hpa)
      (fun _ _ _ h => h)
      (fun _ _ t ⟨h1, h2, h3⟩ => ⟨h1, arrGet_append_list h2 t, h3⟩)
      (fun _ _ j o ⟨h1, h2, h3⟩ hj => ⟨h1, by
        simp only; rw [arrGet_set_ne (by rcases hj with rfl | rfl <;> simp only [S0] <;> omega)]; exact h2, h3⟩)
      ⟨rfl, by simpa [n] using ha, E0, rfl, rfl, rfl⟩
      (by
        intro i hi s hJ _
        obtain ⟨-, h2, -⟩ := hJ
        rw [hm] at hi
        refine ⟨_, h2, ?_⟩
        simp only [m, n] at hi ⊢
        have hin : i < xs.length - i := by omega
        simp [hin])
      (by
        intro s hJ _
        obtain ⟨-, h2, -⟩ := hJ
        refine ⟨_, h2, ?_⟩
        rw [hm]; simp [m, n]; omega)
      (by
        intro i hi s hJ _
        obtain ⟨ho, h2, E, hF, hxs, hx⟩ := hJ
        rw [hm] at hi
        simp only [m, n] at hi
        have hlt : n - i - 1 < xs.length := by simp only [n]; omega
        have hsplit : xs.take (n - i) = xs.take (n - i - 1) ++ [xs[n - i - 1]] := by
          have e : n - i = (n - i - 1) + 1 := by omega
          have e2 : xs.take (n - i) = xs.take ((n - i - 1) + 1) := by rw [← e]
          rw [e2, List.take_add_one, List.getElem?_eq_getElem hlt]; simp
        rw [hsplit] at h2
        obtain ⟨E', hy, hxs', hx'⟩ := pop_blk_step (table umMs (k + 1)) c (xs.take m)[i] hF hxs hx h2
        refine ⟨_, hy, rfl, HeapUpd.set (W := fun j => j = pa) (q := pa) rfl _, ho, ?_, E', rfl, hxs', hx'⟩
        simp only
        rw [arrGet_set_self (arrGet_lt h2)]
        congr 2)
    have hcb := callBlockO_ok (st := S0) hrun hJ.2.2.choose_spec.1
    refine ⟨{ s' with env := hJ.2.2.choose, frames := st.frames }, ?_, hJ.1, ?_, ?_⟩
    · erw [hcb]
    · have hk : (xs.take m).map keyNorm = (xs.take m).map id :=
        List.map_congr_left (fun v hv => keyNorm_of_ok (hkey v (List.mem_of_mem_take hv)))
      rw [hag, hk, uniqKeysL_map, uniqByL_id]
    · have e : xs.length - min ((xs.length + 1) / 2) xs.length = xs.length / 2 := by omega
      simpa [n, m, e] using hJ.2.1
  obtain ⟨S2, hb, ho, hag, hpa'⟩ := hb
  exact ⟨_, table_call (m := UniqMutating.«uniq_pop_half») rfl rfl hb, ho, hag, hpa'⟩

end SpinelSem.Specs.UniqMutating
