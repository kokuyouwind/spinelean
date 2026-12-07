import SpinelSem.EnumrRevChainLemmas
import SpinelSem.EnumrConsNextLemmas

/-!
# 段階130: `reverse_each` の Enumerator を `each_cons` で包んだ Enumerator の `next`

docs/decisions/2026-12-07-enumerator-rev-cons-next.md。`n.times.reverse_each.each_cons(m)` を `next` で回す。

段階129 で `each_slice` に入れた「中の `%each_pack` の約束を呼び出しの時点のヒープの長さ `L` ごとに受け取る形」を `each_cons` にも
入れた（`EnumrConsNextLemmas.lean` の `enumr_each_cons_stopsG`・`enumr_each_cons_stopsL`・`enumr_cons_enumr_packStopsL`）。
ここではそれを `reverse_each` の Enumerator の約束（`enumr_rev_enumr_chunkStopsL`）につなぐ。

- `times_rev_cons_src`: `n.times.reverse_each.each_cons(m)` の Enumerator の `%each_pack` と `%next_ok` が `next` の前提を満たす
- `times_rev_cons_next`・`times_rev_cons_next_end`: `next` は `i` 番目に `(timesVals n).reverse` の `i` 番目からの `m` 個の新しい
  配列を返し、最後まで回ったら StopIteration
-/

namespace SpinelSem

/-- `n.times.reverse_each.each_cons(m)` の Enumerator（番地 `d`）の `%each_pack` と `%next_ok` は、`next`・`peek` の前提（深さ 4）を
満たす。値は `n - 1, n - 2, …, 0` の長さ `m` の窓。 -/
theorem times_rev_cons_src {ms : Methods} {a b d m : Nat} {N : Int} {fsa fsb : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_cons&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hO : EnumObj h d (.ref "Enumerator" b) (.sym "each_cons") (.int m))
    (hfb : fieldsGet h b = some fsb) (hrb : Env.lookup fsb enumrRecv = .ref "Enumerator" a)
    (hmb : Env.lookup fsb enumrMeth = .sym "reverse_each")
    (hfa : fieldsGet h a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N) (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hm : 0 < m) (hm' : m < 2 ^ 62) (hfuel : N.toNat < c.fuel)
    (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    PackSeqR ms c h d 4 (N.toNat + 1 - m) (eachConsR (timesVals N).reverse m) ∧ NextOkNilD ms h d 4 := by
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  have hal : a < h.length := fieldsGet_lt hfa
  have hbl : b < h.length := fieldsGet_lt hfb
  have hlen : (timesVals N).reverse.length = N.toNat := by simp [timesVals]
  refine ⟨?_, ?_⟩
  · rw [← hlen]
    refine packSeqR_of_stopsW (fun k => ?_)
    refine enumr_cons_enumr_packStopsL (W := fun _ => False) (k := k + 2) (hms _ (by decide)) hms1 (fun h => h)
      (fun _ _ h => h) hf hrecv hmeth harg hm hm' (by rw [hlen]; exact hfuel) (fun L => ?_)
    rw [List.length_reverse]
    refine enumr_rev_enumr_chunkStopsL (W := fun j => False ∨ (h.length ≤ j ∧ j ≠ L)) (k := k) (ys := timesVals N)
      (hms _ (by decide)) hms3 (fun h => h.elim id (fun h => by omega)) (fun h => h.elim id (fun h => h.2 rfl)) hfb hrb hmb
      (by simpa [timesVals] using hfuel) (by simpa [timesVals] using hmode) ?_
    exact times_packStopsW hms (fun h => h.elim (fun h => h.elim id (fun h => by omega)) (by omega)) hfa hra hma
      (by simpa [timesVals] using hfuel)
  · have hb2 : NextOkNilD ms h b 2 :=
      chain_nextOkNil (.inr (.inr rfl)) hms hfb hrb hmb
        (nextOkNilD_mono (nextOkNilD_of (plain_nextOkNil hms hfa hra rfl rfl rfl)) 1)
        (fun k c st hst => restartable_int (k := k + 1) hms2 (hst ▸ hfa) hra)
    exact chain_nextOkNil (.inr (.inl rfl)) hms hf hrecv hmeth (nextOkNilD_mono hb2 1)
      (fun k c st hst => restartable_enumr (k := k + 3) hms2 (hst ▸ hfb) hrb
        (fun s hs => restartable_int (k := k + 2) hms2 (hs ▸ hst ▸ hfa) hra))

/-- **`n.times.reverse_each.each_cons(m)` の `next`**: 番地 `d` の Enumerator が、`n.times` の Enumerator（番地 `a`）の
`reverse_each` の Enumerator（番地 `b`）の `each_cons(m)` を覚え、次に返す位置が `i`（`peek` で覚えた値がない）で、`i` が窓の数
より小さければ、`next` は `n - 1, n - 2, …, 0` の `i` 番目からの `m` 個の新しい配列を返し、位置を `i + 1` に進める
（ほかの番地は、末尾に足すほかは変えない）。 -/
theorem times_rev_cons_next {ms : Methods} {k a b d m i : Nat} {N : Int} {fsa fsb : List (String × Value)} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_cons&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hE : EnumSt st.heap d (.ref "Enumerator" b) (.sym "each_cons") (.int m) i none)
    (hfb : fieldsGet st.heap b = some fsb) (hrb : Env.lookup fsb enumrRecv = .ref "Enumerator" a)
    (hmb : Env.lookup fsb enumrMeth = .sym "reverse_each")
    (hfa : fieldsGet st.heap a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N)
    (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hm : 0 < m) (hm' : m < 2 ^ 62) (hil : i < N.toNat + 1 - m) (hfuel : N.toNat < c.fuel)
    (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    ∃ q t st', table ms (k + 7) "Enumerator#next" [.ref "Enumerator" d] c st = (.ok (.ref "Array" q), st') ∧
      arrGet (st.heap ++ t) q = some (((timesVals N).reverse.drop i).take m) ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap d (.ref "Enumerator" b) (.sym "each_cons") (.int m) (i + 1) none ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ d → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨hpack, hok⟩ := times_rev_cons_src hms hms1 hms2 hms3 hE.obj hfb hrb hmb hfa hra hma hm hm' hfuel hmode
  obtain ⟨v, t, st', h1, ⟨q, rfl, hq⟩, rest⟩ := enum_next_r (k := k) hms hE hpack hok hil
    (hmode.imp id (fun h => by omega))
  exact ⟨q, t, st', h1, hq, rest⟩

/-- **最後まで回った `n.times.reverse_each.each_cons(m)` の `next`**: 位置 `i` が窓の数以上なら、`next` は StopIteration を
起こし、終わった印を立てる。 -/
theorem times_rev_cons_next_end {ms : Methods} {k a b d m i : Nat} {N : Int} {fsa fsb : List (String × Value)} {c : Ctx}
    {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_cons&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hms3 : NoDef ms "Enumerator#reverse_each&")
    (hE : EnumSt st.heap d (.ref "Enumerator" b) (.sym "each_cons") (.int m) i none)
    (hfb : fieldsGet st.heap b = some fsb) (hrb : Env.lookup fsb enumrRecv = .ref "Enumerator" a)
    (hmb : Env.lookup fsb enumrMeth = .sym "reverse_each")
    (hfa : fieldsGet st.heap a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N)
    (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hm : 0 < m) (hm' : m < 2 ^ 62) (hil : N.toNat + 1 - m ≤ i) (hfuel : N.toNat < c.fuel)
    (hmode : c.mode = .cruby ∨ N.toNat < 9223372036854775807) :
    ∃ t res st', table ms (k + 7) "Enumerator#next" [.ref "Enumerator" d] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumDone st'.heap d (.ref "Enumerator" b) (.sym "each_cons") (.int m) ∧ enumResultOf st'.heap d = res ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ d → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨hpack, hok⟩ := times_rev_cons_src hms hms1 hms2 hms3 hE.obj hfb hrb hmb hfa hra hma hm hm' hfuel hmode
  exact enum_next_end_r (k := k) hms hE hpack hok hil (hmode.imp id (fun h => by omega))

end SpinelSem
