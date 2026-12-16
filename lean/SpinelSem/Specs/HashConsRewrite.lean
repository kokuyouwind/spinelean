import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashConsRewrite
import SpinelSem.HashSliceConsContentsLemmas

/-!
# tests/programs/hash_cons_rewrite.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashConsRewrite.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashConsRewrite.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashConsRewrite.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashConsRewrite

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_cons_rewrite.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashConsRewrite.program =
      { stdout := "{0 => 5, 1 => 7, 2 => 5, 3 => 7, 4 => 5}\n{0 => 5, 1 => 7, 2 => 9, 3 => 5, 4 => 7, 5 => 9, 6 => 5}\n{0 => :a, 1 => :b}\n{0 => 1}\n{0 => 3, 1 => 3, 2 => 3}\n[[[0, 1], [1, 1]], [[1, 1], [2, 2]], [[2, 2], [3, 3]], [[3, 3], [4, 5]], [[4, 5], [5, 8]]]\n{0 => 1, 1 => 1, 2 => 2, 3 => 3, 4 => 5, 5 => 8}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_cons_rewrite.rb のメソッド表。 -/
def cvMs : Methods := [HashConsRewrite.«cycle_vals»]

theorem cvMs_nodef : NoDef cvMs "Hash#each_cons&" := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- キーが `s, s + 1, …, s + L - 1` の整数で、キー `j` の値が `f j` の組の列。 -/
def keyed (f : Nat → Value) (s L : Nat) : List (Value × Value) := (List.range' s L).map (fun j : Nat => (Value.int (j : Int), f j))

@[simp] theorem keyed_length (f : Nat → Value) (s L : Nat) : (keyed f s L).length = L := by simp [keyed]

theorem keyed_getElem? (f : Nat → Value) (L i : Nat) (hi : i < L) : (keyed f 0 L)[i]? = some (.int i, f i) := by
  simp [keyed, hi]

theorem keyed_congr {f g : Nat → Value} {s L : Nat} (h : ∀ j, s ≤ j → j < s + L → f j = g j) : keyed f s L = keyed g s L := by
  simp only [keyed]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range'_1] at hj
  rw [h j hj.1 hj.2]

theorem keyed_lookup (f : Nat → Value) (s L x : Nat) :
    (keyed f s L).lookup (.int x) = if s ≤ x ∧ x < s + L then some (f x) else none := by
  induction L generalizing s with
  | zero => simp [keyed]
  | succ L ih =>
    simp only [keyed, List.range'_succ, List.map_cons, List.lookup] at ih ⊢
    by_cases hx : x = s
    · subst hx; simp
    · have : (Value.int (x : Int) == Value.int (s : Int)) = false := by simp; omega
      rw [this]
      simp only
      rw [ih (s + 1)]
      by_cases h1 : s + 1 ≤ x ∧ x < s + 1 + L
      · simp [h1, show s ≤ x ∧ x < s + (L + 1) by omega]
      · simp [h1]; omega

theorem keyed_update (f : Nat → Value) (s L x : Nat) (y : Value) :
    (keyed f s L).map (fun p => if p.1 = .int x then (.int x, y) else p) = keyed (fun j => if j = x then y else f j) s L := by
  simp only [keyed, List.map_map]
  apply List.map_congr_left
  intro j _
  by_cases h : j = x
  · subst h; simp
  · have : (Value.int (j : Int) = Value.int (x : Int)) = False := by simp; omega
    simp [this, h]

/-- 回している最中の Hash の既にあるキーへの `h[k] = v`: 値だけを書き換える（`each` の数はそのまま）。 -/
theorem hash_set_existing {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (h : hashGet st.heap a = some (es, d, n)) {k : Value} (hk : hashKeyIn es k = true) (hl : (hashLookup es k).isSome = true)
    (v : Value) :
    hashSendO a "[]=" [k, v] st = (.ok v, st.setHeap a (.hash (hashInsert es k v) d n)) := by
  have hl' : hashLookup es k ≠ none := by cases h' : hashLookup es k <;> simp_all
  simp [hashSendO, h, hk, hl']

/-!
### 窓の最初の組の値を、まだ読んでいない組に書く

`cycle_vals(h, k)` は `h.each_cons(k) { |w| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x) }; h`。Hash の `each_cons` の `each` は組を
その都度読むので、ブロックがまだ読んでいない組の値を書き換えると、書き換えた値が後の窓に入る（`hash_each_cons_mut`）。キーが
`0, 1, …, L - 1` の Hash で、`j` 番目の窓は `j + k` 番目の組の値を `j` 番目の組の値に書き換え、`j + k` 番目の組はその後に読む。
なので `i` 個の窓を渡したあと、`k + i` 番目より前の組の値は `j % k` 番目のはじめの値になっている（`stageV`）。
-/

/-- `i` 個の窓を渡したあとの値: `K + i` 番目より前は書き換えたあとの値 `f (j % K)`、ほかは元の値。 -/
def stageV (f : Nat → Value) (K i : Nat) (j : Nat) : Value := if j < K + i then f (j % K) else f j

/-- **`cycle_vals` の仕様**: 番地 `ha` の Hash の組が、キーが `0, 1, …, L - 1` で `j` の値が `f j`（`keyed f 0 L`）、既定値 `d`、
動いている `each` の数 `m` のとき、`cycle_vals(h, K)`（`0 < K ≤ L`）は Hash の値をはじめの `K` 個を繰り返したもの（`j` の値が
`f (j % K)`）に書き換えて、その Hash を返す。キー・既定値・`each` の数と出力は変えない。前提は、`2 * L < 2^62`（`j + K` が Integer に
収まる）と、`L` が繰り返しの上限より小さいこと。 -/
theorem cycle_vals_call (kk ha : Nat) (f : Nat → Value) (L : Nat) (d : Value) (m K : Nat) (c : Ctx) (st : St)
    (hh : hashGet st.heap ha = some (keyed f 0 L, d, m)) (hK : 0 < K) (hKL : K ≤ L) (hL : 2 * L < 2 ^ 62)
    (hfuel : L < c.fuel) :
    ∃ st', table cvMs (kk + 4) "cycle_vals" [.ref "Hash" ha, .int K] c st = (.ok (.ref "Hash" ha), st') ∧
      st'.out = st.out ∧ hashGet st'.heap ha = some (keyed (fun j => f (j % K)) 0 L, d, m) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hh)).1
  have hK' : K < 2 ^ 62 := by omega
  let F := keyed (fun j => f (j % K)) 0 L
  let E0 : Env := [("h", Value.ref "Hash" ha), ("k", Value.int K)]
  have hb : ∃ S2, denote (table cvMs (kk + 3)) HashConsRewrite.«cycle_vals».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.ref "Hash" ha), S2) ∧ S2.out = st.out ∧ hashGet S2.heap ha = some (F, d, m) := by
    rw [HashConsRewrite.Code.«cycle_vals_eq»]
    simp only [HashConsRewrite.Code.«cycle_vals», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [show [("h", Value.ref "Hash" ha), ("k", Value.int K)] = E0 from rfl, hlh, hlk, bindO_ok]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_cons") = "Hash#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ hashGet s.heap ha = some (keyed (stageV f K i) 0 L, d, m + 1)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_mut (W := (· = ha)) (k := kk) (a := ha) (h := st.heap) (F := F)
      cvMs_nodef hK hK' (by simp [F]; omega) (by simp [F]) hal (fun j hj hja => by omega)
      Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J (fun _ _ => False)
      (HeapUpd.refl _ _) hh (fun i s e h => h) (fun i s t h => ⟨h.1, h.2.1, hashGet_append_left h.2.2⟩)
      ⟨rfl, rfl, by
        have hst0 : keyed (stageV f K 0) 0 L = keyed f 0 L := keyed_congr (fun j _ hj => by
          unfold stageV
          by_cases h : j < K + 0
          · rw [ite_eq_left h, Nat.mod_eq_of_lt (by omega)]
          · rw [ite_eq_right h])
        rw [hst0]
        simp [hashGet, hal]⟩
      (by
        intro i hi s ⟨_, _, hg⟩
        refine ⟨_, _, _, hg, by simp [F, keyed_length], ?_⟩
        simp only [F, keyed_length] at hi
        rw [keyed_getElem? _ _ _ hi]
        simp [F, keyed, stageV, show i < K + (i + 1 - K) by omega])
      (by
        intro i hil s v ⟨ho, hfr, hgs⟩ _ hR
        simp only [F, keyed_length] at hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        have hi0 : i < L := by omega
        obtain ⟨p0, kv, he, hv0, hp0L, hp0g⟩ := hp 0 (by omega)
        rw [Nat.add_zero] at he
        have hkv : kv = (.int i, f (i % K)) := by
          rw [show F = keyed (fun j => f (j % K)) 0 L from rfl, keyed_getElem? _ _ _ hi0] at he
          exact (Option.some.inj he).symm
        subst hkv
        have hps0 : 0 < ps.length := by omega
        have hw0 : arrIndex ps 0 = .ref "Array" p0 := by
          rw [← hv0]; simp [arrIndex, normIndex, hps0]
        have hsl : ha < s.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        let Ew := E0.set "w" (.ref "Array" q)
        have hlw : Ew.lookup "w" = .ref "Array" q := by simp [Ew, E0, Env.set, Env.lookup]
        have hlk' : Ew.lookup "k" = .int K := by simp [Ew, E0, Env.set, Env.lookup, List.lookup]
        have hfit : Fits c.mode ((i : Int) + (K : Int)) := fits_of_or (.inr ⟨by omega, by omega⟩)
        simp only [hbind, show E0.set "w" (.ref "Array" q) = Ew from rfl, RubyM.bind_run, var_run, hlw, bindO_ok,
          lit_run (fits_zero' c.mode), dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
        simp only [bindO_ok, hw0, dispatch_array]
        rw [arr_index_run (st := { env := Ew, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g, arrIndex_pair_zero]
        simp only [bindO_ok, hlk']
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_add hfit, ← Int.natCast_add]
        simp only [liftE, bindO_ok, assign_run]
        let Ex := Ew.set "x" (Value.int ((i + K : Nat) : Int))
        have hlh' : Ex.lookup "h" = .ref "Hash" ha := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hlx : Ex.lookup "x" = .int ((i + K : Nat) : Int) := by simp [Ex, Env.set, Env.lookup]
        have hlw' : Ex.lookup "w" = .ref "Array" q := by simp [Ex, Ew, E0, Env.set, Env.lookup, List.lookup]
        have hkin : ∀ es : List (Value × Value), hashKeyIn es (.int ((i + K : Nat) : Int)) = true :=
          fun es => hashKeyIn_of_ok es rfl
        simp only [show Ew.set "x" (Value.int ((i + K : Nat) : Int)) = Ex from rfl, hlh', hlx, dispatch_hash]
        rw [hash_key (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)]
        simp only [bindO_ok, hashLookup_int, keyed_lookup]
        have hres : restoreVars E0 ["w", "x"] Ex = E0 := by
          simp [restoreVars, Ex, Ew, E0, Env.set, List.filter, List.lookup]
        have hone : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
        by_cases hlt : i + K < L
        · simp only [show 0 ≤ i + K ∧ i + K < 0 + L by omega, and_self, ↓reduceIte, Option.isSome_some, Value.truthy,
            RubyM.bind_run, var_run, hlh', hlx, hlw', bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp only [bindO_ok, hw0, lit_run hone, dispatch_array]
          rw [arr_index_run (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) rfl hp0g,
            arrIndex_pair_one]
          simp only [bindO_ok, dispatch_hash]
          rw [hash_set_existing (st := { env := Ex, out := s.out, heap := s.heap, frames := st.frames }) hgs (hkin _)
            (by rw [hashLookup_int, keyed_lookup]; simp; omega)]
          simp only [retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ha)) rfl _, ho, ?_, ?_⟩
          · show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · have hins : hashInsert (keyed (stageV f K i) 0 L) (Value.int ((i + K : Nat) : Int)) (f (i % K)) =
                keyed (stageV f K (i + 1)) 0 L := by
              rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp)), keyed_lookup,
                ite_eq_left (show 0 ≤ i + K ∧ i + K < 0 + L by omega), Option.isSome_some, ite_eq_left rfl, keyed_update]
              apply keyed_congr
              intro j _ _
              unfold stageV
              by_cases hj : j = i + K
              · subst hj
                rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_mod_right]
              · rw [ite_eq_right hj]
                by_cases h2 : j < K + i
                · rw [ite_eq_left h2, ite_eq_left (by omega)]
                · rw [ite_eq_right h2, ite_eq_right (by omega)]
            simp only [St.setHeap]
            rw [hins]
            simp [hashGet, hsl]
        · simp only [show ¬ (0 ≤ i + K ∧ i + K < 0 + L) by omega, ↓reduceIte, Option.isSome_none, Value.truthy,
            Bool.false_eq_true, RubyM.pure_run]
          simp only [retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
          · show restoreVars E0 ["w", "x"] Ex :: st.frames = E0 :: st.frames
            rw [hres]
          · have hsame : keyed (stageV f K (i + 1)) 0 L = keyed (stageV f K i) 0 L := by
              apply keyed_congr
              intro j _ hj
              unfold stageV
              by_cases h2 : j < K + i
              · rw [ite_eq_left h2, ite_eq_left (by omega)]
              · rw [ite_eq_right h2, ite_eq_right (by omega)]
            rw [hsame]
            exact hgs)
    simp only [F, keyed_length] at hcase
    rcases hcase with ⟨v', s1, rfl, -, ⟨ho, hfr, hgs⟩, rfl⟩ | ⟨e, s1, rfl, hf, -⟩
    · rw [hashIterSet_heap (heap_of_hashGet hgs)] at hrun
      have hcb := callBlockO_ok (st := ⟨E0, st.out, st.heap, st.frames⟩) hrun hfr
      erw [hcb]
      have hs1 : ha < s1.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet hgs)).1
      have hfin : keyed (stageV f K (L + 1 - K)) 0 L = F := keyed_congr (fun j _ hj => by
        unfold stageV
        rw [ite_eq_left (by omega)])
      let Hf : Heap := s1.heap.set ha (HeapObj.hash (keyed (stageV f K (L + 1 - K)) 0 L) d m)
      refine ⟨St.mk E0 s1.out Hf st.frames, ?_, ho, ?_⟩
      · simp [bindO, E0, Env.lookup, List.lookup, Hf]
      · simp [Hf, hashGet, hs1, hfin]
    · exact hf.elim
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := HashConsRewrite.«cycle_vals») rfl rfl hb, ho, hag⟩

end SpinelSem.Specs.HashConsRewrite
