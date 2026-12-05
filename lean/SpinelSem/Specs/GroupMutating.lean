import SpinelSem.SpecSupport
import SpinelSem.FromRuby.GroupMutating
import SpinelSem.GroupHashLemmas
import SpinelSem.Specs.UniqMutating
import SpinelSem.Specs.UniqRangeHash

/-!
# tests/programs/group_mutating.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`GroupMutating.Code.<メソッド名>`）と、
それが評価器と一致すること（`GroupMutating.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/GroupMutating.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.GroupMutating

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/group_mutating.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel GroupMutating.program =
      { stdout := "{1 => [1], 2 => [2], 3 => [3]}\n[1, 2]\n{7 => [7]}\n{}\n[{1 => [1, 3], 0 => [8, 10, 80, 30]}, [1, 8, 3, 10, 80, 30]]\n[{0 => [20], 1 => [31]}, [20, 31]]\n[{\"a\" => [[1, \"a\"], [3, \"a\"]], \"b\" => [[2, \"b\"]], \"c\" => [[4, \"c\"]]}, [1, 2, 3, 4]]\n[{1 => [[\"x\", 1], [\"y\", 1]]}, [\"x\", \"y\"]]\n[{}, []]\n[{0 => [[1, 10], [3, 32]], 1 => [[2, 21]]}, {1 => 10, 2 => 21, 3 => 32}]\n[{0 => [[5, 0]]}, {5 => 0}]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階96: 受け手の配列を書き換えるブロックの `group_by` と、Hash の `group_by`

`group_pop_half` のブロック `{ |x| xs.pop; x }` は `uniq_pop_half`（uniq_mutating.rb）と同じなので、ブロックの1回は
`UniqMutating.pop_blk_step` を使い、一般の仕様 `arr_group_by_blk_mut_inv` に、読む要素の列 `xs.take ((n + 1) / 2)` と、不変条件
「`i` 番目を渡す前は、配列が `xs.take (n - i)`」を渡す。`hash_group_seen` のブロック `{ |k, v| seen << k; v }` は
`hash_uniq_seen`（uniq_range_hash.rb）と同じなので、`UniqRangeHash.seen_blk_step` を使い、`hash_group_by_blk_inv` に渡す。
-/

/-- group_mutating.rb のメソッド表。 -/
def gmMs : Methods := [GroupMutating.«group_pop_half», GroupMutating.«group_grow», GroupMutating.«hash_group_seen»,
  GroupMutating.«hash_group_bump»]

theorem gmMs_agroup : NoDef gmMs "Array#group_by&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem gmMs_hgroup : NoDef gmMs "Hash#group_by&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`group_pop_half` の仕様**: どの要素も Hash のキーにできる値（`hashKeyOk`: Integer・String・Symbol・nil・true・false）の配列
`xs`（長さ `n`）について、`group_pop_half(xs)`（`xs.group_by { |x| xs.pop; x }`）は新しい Hash（番地 `st.heap.length`）を返し、
その組と値の配列は、前から `(n + 1) / 2` 個（半分の切り上げ）の要素をそれ自身をキーにして集めた `GroupAt`。元の配列には前から
`n / 2` 個（半分の切り捨て）が残る。出力は変えない。前提は、要素の数が繰り返しの上限より小さいこと。 -/
theorem group_pop_half_call (k pa : Nat) (xs : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some xs) (hkey : ∀ v ∈ xs, hashKeyOk v = true) (hfuel : xs.length < c.fuel) :
    ∃ st' ps, table gmMs (k + 2) "group_pop_half" [.ref "Array" pa] c st =
      (.ok (.ref "Hash" st.heap.length), st') ∧ st'.out = st.out ∧
      GroupAt st.heap.length ps (xs.take ((xs.length + 1) / 2)) (xs.take ((xs.length + 1) / 2)) st'.heap ∧
      arrGet st'.heap pa = some (xs.take (xs.length / 2)) := by
  have hfb : enumFallback "Array" "group_by" true = true := by decide
  have hpa : pa < st.heap.length := arrGet_lt ha
  let n := xs.length
  let m := (n + 1) / 2
  have hb : ∃ S2 ps, denote (table gmMs (k + 1)) GroupMutating.«group_pop_half».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } =
        (.ok (.ref "Hash" st.heap.length), S2) ∧ S2.out = st.out ∧
      GroupAt st.heap.length ps (xs.take m) (xs.take m) S2.heap ∧ arrGet S2.heap pa = some (xs.take (n / 2)) := by
    rw [GroupMutating.Code.«group_pop_half_eq»]
    simp only [GroupMutating.Code.«group_pop_half», RubyM.bind_run, var_run, bindO_ok]
    simp [sendBlock, blockDispatchO, hfb, Env.lookup]
    simp only [blockM]
    let E0 : Env := [("xs", .ref "Array" pa)]
    let S0 : St := ⟨E0, st.out, st.heap, st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] (UniqMutating.popBody (table gmMs (k + 1)) c)) }
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ arrGet s.heap pa = some (xs.take (n - i)) ∧
      ∃ E, s.frames = E :: st.frames ∧ List.lookup "xs" E = some (.ref "Array" pa) ∧ List.lookup "x" E = none
    have hm : (xs.take m).length = m := by simp [m, n]; omega
    obtain ⟨s', ps, hrun, -, -, hG, hJ⟩ := arr_group_by_blk_mut_inv (ms := gmMs) (k := k) (c := c')
      (st := { S0 with frames := E0 :: st.frames }) (W := fun j => j = pa) (J := J) (b := pa) (xs := xs.take m)
      (ks := xs.take m) gmMs_agroup rfl (by rw [hm]; simp [c', m, n]; omega) rfl
      (fun v hv => hashKeyLike_of_ok (hkey v (List.mem_of_mem_take hv)))
      (by rw [List.countP_eq_zero.2 (fun v hv => by simp [isNaNKey_of_ok (hkey v (List.mem_of_mem_take hv))])]; omega)
      (fun j hj => by subst hj; exact hpa)
      (fun _ _ _ h => h)
      (fun _ _ t ⟨h1, h2, h3⟩ => ⟨h1, arrGet_append_list h2 t, h3⟩)
      (fun _ _ j o ⟨h1, h2, h3⟩ hj => ⟨h1, by
        simp only; rw [arrGet_set_ne (by simp only [S0] at hj; omega)]; exact h2, h3⟩)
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
        obtain ⟨E', hy, hxs', hx'⟩ := UniqMutating.pop_blk_step (table gmMs (k + 1)) c (xs.take m)[i] hF hxs hx h2
        refine ⟨_, hy, rfl, HeapUpd.set (W := fun j => j = pa) (q := pa) rfl _, ho, ?_, E', rfl, hxs', hx'⟩
        simp only
        rw [arrGet_set_self (arrGet_lt h2)]
        congr 2)
    have hcb := callBlockO_ok (st := S0) hrun hJ.2.2.choose_spec.1
    refine ⟨{ s' with env := hJ.2.2.choose, frames := st.frames }, ?_, hJ.1, ⟨ps, hG⟩, ?_⟩
    · erw [hcb]
    · have e : xs.length - min ((xs.length + 1) / 2) xs.length = xs.length / 2 := by omega
      simpa [n, m, e] using hJ.2.1
  obtain ⟨S2, ps, hb, ho, hG, hpa'⟩ := hb
  exact ⟨_, ps, table_call (m := GroupMutating.«group_pop_half») rfl rfl hb, ho, hG, hpa'⟩

/-- **`hash_group_seen` の仕様**: 値がどれも Hash のキーにできる値（`hashKeyOk`）の Hash（番地 `a`、組 `es`）について、
`hash_group_seen(h)`（`seen = []; g = h.group_by { |k, v| seen << k; v }; [g, seen]`）は、`[g, seen]` の新しい配列を返す。`seen`
はキーを順に全部集めた配列、`g` は新しい Hash（番地 `st.heap.length + 1`）で、組ごとに作った配列の番地の列 `qs`（`es` を順に
指す）を、組の値をキーにして集めた `GroupAt`。出力は変えない。前提は、組の数が繰り返しの上限より小さいこと。 -/
theorem hash_group_seen_call (k a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (c : Ctx) (st : St)
    (ha : hashGet st.heap a = some (es, d, n)) (hkey : ∀ kv ∈ es, hashKeyOk kv.2 = true) (hfuel : es.length < c.fuel) :
    ∃ st' p ps qs, table gmMs (k + 2) "hash_group_seen" [.ref "Hash" a] c st = (.ok (.ref "Array" p), st') ∧
      st'.out = st.out ∧ arrGet st'.heap p = some [.ref "Hash" (st.heap.length + 1), .ref "Array" st.heap.length] ∧
      arrGet st'.heap st.heap.length = some (es.map Prod.fst) ∧ PairsAt st'.heap qs es ∧
      GroupAt (st.heap.length + 1) ps (qs.map (.ref "Array")) (es.map Prod.snd) st'.heap := by
  have hb : ∃ S2 p ps qs, denote (table gmMs (k + 1)) GroupMutating.«hash_group_seen».body c
      { st with env := ["h"].zip [Value.ref "Hash" a] } = (.ok (.ref "Array" p), S2) ∧ S2.out = st.out ∧
      arrGet S2.heap p = some [.ref "Hash" (st.heap.length + 1), .ref "Array" st.heap.length] ∧
      arrGet S2.heap st.heap.length = some (es.map Prod.fst) ∧ PairsAt S2.heap qs es ∧
      GroupAt (st.heap.length + 1) ps (qs.map (.ref "Array")) (es.map Prod.snd) S2.heap := by
    rw [GroupMutating.Code.«hash_group_seen_eq»]
    simp only [GroupMutating.Code.«hash_group_seen», RubyM.bind_run, var_run, bindO_ok, assign_run]
    simp [Env.lookup, Env.set, List.lookup, arrLit, allocO]
    have hfb : enumFallback "Hash" "group_by" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb]
    simp only [blockM]
    let q := st.heap.length
    let E0 : Env := [("seen", .ref "Array" q), ("h", .ref "Hash" a)]
    let S0 : St := ⟨E0, st.out, st.heap ++ [.arr []], st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["k", "v"] ["k", "v"] (UniqRangeHash.seenBody (table gmMs (k + 1)) c)) }
    let J : Nat → St → Prop := fun i s => s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      arrGet s.heap q = some ((es.take i).map Prod.fst)
    let ks : List Value := es.map Prod.snd
    have hset : ∀ (H : Heap) j o, j ≠ q → arrGet (H.set j o) q = arrGet H q := fun H j o hj => by
      simp only [arrGet]; rw [List.getElem?_set_ne hj]
    obtain ⟨s', ps, qs, hrun, -, -, hqs, hG, ho, hF, hq⟩ := hash_group_by_blk_inv (ms := gmMs) (k := k) (c := c')
      (st := { S0 with frames := E0 :: st.frames }) (W := fun j => j = q) (J := J) (ks := ks) gmMs_hgroup rfl
      (hashGet_append_left ha) hfuel (by simp [ks])
      (by intro v hv; obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hv; exact hashKeyLike_of_ok (hkey kv hkv))
      (by rw [List.countP_eq_zero.2 (by
            intro v hv; obtain ⟨kv, hkv, rfl⟩ := List.mem_map.1 hv; simp [isNaNKey_of_ok (hkey kv hkv)])]; omega)
      (fun j hj => by
        subst hj
        have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet ha)).1
        exact ⟨by simp only [S0, List.length_append, List.length_singleton]; exact Nat.lt_succ_self _, by omega⟩)
      (fun _ _ _ h => h)
      (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, arrGet_append_left h3⟩)
      (fun _ _ j _ ⟨h1, h2, h3⟩ hj => ⟨h1, h2, by rw [hset _ _ _ (by simp [S0] at hj; omega)]; exact h3⟩)
      (fun _ _ _ _ ⟨h1, h2, h3⟩ _ => ⟨h1, h2, by
        have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 (heap_of_hashGet ha)).1
        rw [hset _ _ _ (by omega)]; exact h3⟩)
      ⟨rfl, rfl, by simp [S0, q, arrGet]⟩ (by
        intro i hi s p ⟨ho, hF, hq⟩ _ hp
        have hs := UniqRangeHash.seen_blk_step (table gmMs (k + 1)) c hF rfl rfl rfl hp hq
        refine ⟨{ s with heap := s.heap.set q (.arr ((es.take i).map Prod.fst ++ [es[i].1])) }, ?_, rfl,
          HeapUpd.set (W := fun j => j = q) rfl _, ho, hF, ?_⟩
        · have hk : ks[i]'(by simp [ks]; omega) = es[i].2 := List.getElem_map _
          rw [hk]; exact hs
        · have hql : q < s.heap.length := arrGet_lt hq
          show arrGet (s.heap.set q _) q = _
          simp only [arrGet]; rw [List.getElem?_set_self hql, take_succ_snoc hi, List.map_append]; rfl)
    have hcb := callBlockO_ok (st := S0) hrun hF
    erw [hcb]
    have hseen : List.lookup "seen" (List.filter (fun x => x.fst != "g") E0) = some (.ref "Array" q) := rfl
    simp [bindO, hseen]
    refine ⟨_, _, ⟨rfl, rfl⟩, ho, by simp [arrGet, S0, q], ?_, ps, qs, hqs.mono (fun p ys h => arrGet_append_left h), ?_⟩
    · rw [arrGet_append_left hq]; simp
    · simpa [S0, q] using hG.append _
  obtain ⟨S2, p, ps, qs, hb, ho, hp, hs, hqs, hG⟩ := hb
  exact ⟨_, p, ps, qs, table_call (m := GroupMutating.«hash_group_seen») rfl rfl hb, ho, hp, hs, hqs, hG⟩

end SpinelSem.Specs.GroupMutating
