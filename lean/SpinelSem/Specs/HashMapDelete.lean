import SpinelSem.EnumLemmas
import SpinelSem.EnumrValsLemmas
import SpinelSem.FromRuby.HashMapDelete
import SpinelSem.HashIterDeleteLemmas
import SpinelSem.SpecSupport

/-!
# tests/programs/hash_map_delete.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashMapDelete.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashMapDelete.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashMapDelete.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashMapDelete

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_map_delete.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashMapDelete.program =
      { stdout := "[[1, 2], [3, 4]]\n[[5, 7], [6, 8]]\n[]\n[1, 3]\n[5, 6, 9]\n[[1, 2], [3, 4]]\n2\n3\n4\n20\n2\n20\n[110, 330, 550]\n{1 => 10, 3 => 30, 5 => 50}\n70\n{1 => 10, 2 => 20, 4 => 40}\n11\n{1 => 10, 2 => 20, 3 => 30}\n1\n{1 => 10, 2 => 20}\n[1, 3]\n{1 => 10, 3 => 30}\n2\n{1 => 10, 2 => 20}\n[3, 30]\n{1 => 10, 3 => 30, 4 => 40}\nfalse\n{1 => 10, 3 => 30}\n[10, 30]\n{1 => 10, 3 => 30}\n[3, 30]\n{1 => 10, 3 => 30}\n3\n{1 => 10, 2 => 20}\n35\n{1 => 10, 2 => 20}\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 互いを指す組を1回ずつ並べる `pairs`

`pairs(h)` は `h.map { |k, v| h.delete(v); [k, v] }`。組を渡すたびに、値をキーとする組を消す。消えた組は、まだ渡していなければ
もう渡されない（`map_hash_key_acc`）。キーと値が Integer の Hash について、どの組を渡し、どの組が残るかを、始めの組のキーを順に見る
モデル `pairsVisit` で表す。
-/

/-- hash_map_delete.rb の `pairs` だけのメソッド表。 -/
def pmMs : Methods := [HashMapDelete.«pairs»]

/-- hash_map_delete.rb の `pair_keys` だけのメソッド表。 -/
def pkMs : Methods := [HashMapDelete.«pair_keys»]

/-- Integer の組の列を Hash の組の列にする。 -/
def encP (es : List (Int × Int)) : List (Value × Value) := es.map (fun p => (.int p.1, .int p.2))

/-- 組 `(k, v)` を新しい配列 `[k, v]` にしたもの。 -/
def arrP (p : Int × Int) : HeapObj := .arr [.int p.1, .int p.2]

/-- `pairs` の1回のモデル: いまの組 `s.1` にキー `k` の組 `(k, v)` があれば、それを出した組 `s.2` の後ろに足し、キー `v` の組を
消す。なければ（もう消えていれば）何もしない。 -/
def pairsVisit (s : List (Int × Int) × List (Int × Int)) (k : Int) : List (Int × Int) × List (Int × Int) :=
  match s.1.lookup k with
  | some v => (s.1.filter (fun e => e.1 ≠ v), s.2 ++ [(k, v)])
  | none => s

/-- 始めの組 `es` のキーの前から `n` 個を `pairsVisit` で見たあとの（残る組, 出した組）。 -/
def pairsRun (es : List (Int × Int)) (n : Nat) : List (Int × Int) × List (Int × Int) :=
  ((es.take n).map Prod.fst).foldl pairsVisit (es, [])

theorem pairsRun_succ (es : List (Int × Int)) (i : Nat) (hi : i < es.length) :
    pairsRun es (i + 1) = pairsVisit (pairsRun es i) es[i].1 := by
  simp only [pairsRun, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList, List.map_append, List.foldl_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]

/-- 残る組は、始めの組の部分列。 -/
theorem pairsRun_sublist (es : List (Int × Int)) (n : Nat) : (pairsRun es n).1.Sublist es := by
  induction n with
  | zero => simp [pairsRun]
  | succ n ih =>
    by_cases hn : n < es.length
    · rw [pairsRun_succ es n hn]
      unfold pairsVisit
      split
      · exact (List.filter_sublist).trans ih
      · exact ih
    · have : pairsRun es (n + 1) = pairsRun es n := by
        simp [pairsRun, List.take_of_length_le (show es.length ≤ n + 1 by omega),
          List.take_of_length_le (show es.length ≤ n by omega)]
      rw [this]; exact ih

theorem encP_fst (es : List (Int × Int)) : (encP es).map Prod.fst = (es.map Prod.fst).map Value.int := by
  simp [encP]

theorem encP_nodup {es : List (Int × Int)} (hnd : (es.map Prod.fst).Nodup) : ((encP es).map Prod.fst).Nodup := by
  rw [encP_fst]
  exact List.Pairwise.map _ (fun a b h hab => h (by cases hab; rfl)) hnd

theorem encP_sublist {cur es : List (Int × Int)} (h : cur.Sublist es) :
    ((encP cur).map Prod.fst).Sublist ((encP es).map Prod.fst) := by
  rw [encP_fst, encP_fst]; exact (h.map _).map _

theorem hashLookup_encP (cur : List (Int × Int)) (k : Int) : hashLookup (encP cur) (.int k) = (cur.lookup k).map .int := by
  induction cur with
  | nil => simp [hashLookup, encP]
  | cons e cur ih =>
    simp only [hashLookup, encP, List.map_cons, List.lookup, keyNorm] at ih ⊢
    by_cases h : k = e.1
    · subst h; simp
    · have h1 : (Value.int k == Value.int e.1) = false := by simp [h]
      have h2 : (k == e.1) = false := by simp [h]
      rw [h1, h2]; exact ih

theorem hashErase_encP (cur : List (Int × Int)) (v : Int) :
    hashErase (encP cur) (.int v) = encP (cur.filter (fun e => e.1 ≠ v)) := by
  induction cur with
  | nil => simp [hashErase, encP]
  | cons e cur ih =>
    simp only [hashErase, encP, keyNorm] at ih ⊢
    by_cases h : e.1 = v
    · simp [h, ih]
    · simp [h, ih]

theorem lookup_mem_of_nodup {cur : List (Int × Int)} (hnd : (cur.map Prod.fst).Nodup) {k w : Int}
    (h : (k, w) ∈ cur) : cur.lookup k = some w := by
  induction cur with
  | nil => simp at h
  | cons e cur ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp [List.lookup]
    · have hne : k ≠ e.1 := fun hk => hnd.1 ⟨(k, w), h, hk⟩
      have hb : (k == e.1) = false := by simp [hne]
      simp [List.lookup, hb, ih hnd.2 h]

theorem lookup_none_of_not_mem {cur : List (Int × Int)} {k : Int} (h : k ∉ cur.map Prod.fst) : cur.lookup k = none := by
  induction cur with
  | nil => rfl
  | cons e cur ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hb : (k == e.1) = false := by simp [h.1]
    simp [List.lookup, hb, ih h.2]

/-- `i` 個のキーを見たあとのヒープ: 番地 `ha` の Hash は残る組（既定値 `d`、動いている `each` の数 `n`）で、末尾に出した組の
配列が並ぶ。 -/
def pairsHeap (H : Heap) (ha : Nat) (es : List (Int × Int)) (d : Value) (n i : Nat) : Heap :=
  H.set ha (.hash (encP (pairsRun es i).1) d n) ++ (pairsRun es i).2.map arrP

section pairsHeap
variable {H : Heap} {ha : Nat} {es : List (Int × Int)} {d : Value}

theorem pairsHeap_hashGet (hal : ha < H.length) (n i : Nat) :
    hashGet (pairsHeap H ha es d n i) ha = some (encP (pairsRun es i).1, d, n) := by
  simp only [pairsHeap, hashGet]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_self hal]

theorem pairsHeap_length (n i : Nat) : (pairsHeap H ha es d n i).length = H.length + (pairsRun es i).2.length := by
  simp [pairsHeap]

/-- 後ろに何を足しても、Hash を書き換えるのは `each` の数と残る組だけ。 -/
theorem pairsHeap_set (hal : ha < H.length) (n n' i : Nat) (cur : List (Int × Int)) (X : Heap) :
    (pairsHeap H ha es d n i ++ X).set ha (.hash (encP cur) d n') =
      H.set ha (.hash (encP cur) d n') ++ (pairsRun es i).2.map arrP ++ X := by
  simp only [pairsHeap, List.append_assoc]
  rw [List.set_append_left _ _ (by simp; omega), List.set_set]

/-- まだ残っている組 `(es[i].1, w)` を渡した回: 組を出し、キー `w` の組を消す。 -/
theorem pairsRun_hit (hnd : (es.map Prod.fst).Nodup) {i : Nat} (hi : i < es.length) {w : Int}
    (hmem : (es[i].1, w) ∈ (pairsRun es i).1) :
    pairsRun es (i + 1) = ((pairsRun es i).1.filter (fun e => e.1 ≠ w), (pairsRun es i).2 ++ [(es[i].1, w)]) := by
  have hndc : ((pairsRun es i).1.map Prod.fst).Nodup := hnd.sublist ((pairsRun_sublist es i).map _)
  rw [pairsRun_succ es i hi]; simp [pairsVisit, lookup_mem_of_nodup hndc hmem]

/-- もう消えた組の回: 何も変わらない。 -/
theorem pairsRun_miss {i : Nat} (hie : i < (encP es).length)
    (hnm : (encP es)[i].1 ∉ (encP (pairsRun es i).1).map Prod.fst) :
    pairsRun es (i + 1) = pairsRun es i := by
  have hi : i < es.length := by simpa [encP] using hie
  have hnm' : es[i].1 ∉ (pairsRun es i).1.map Prod.fst := by
    intro hx
    apply hnm
    rw [encP_fst]
    simpa [encP] using List.mem_map_of_mem (f := Value.int) hx
  rw [pairsRun_succ es i hi]; simp [pairsVisit, lookup_none_of_not_mem hnm']

/-- いまの Hash の組のうち、始めの `i` 番目のキーの組は、Integer の組 `(es[i].1, w)` を写したもの。 -/
theorem pairs_entry {cur : List (Int × Int)} {i : Nat} (hi : i < (encP es).length) {e : Value × Value}
    (he : e ∈ encP cur) (hk : e.1 = (encP es)[i].1) :
    ∃ (hi' : i < es.length) (w : Int), e = (.int es[i].1, .int w) ∧ (es[i].1, w) ∈ cur := by
  have hi' : i < es.length := by simpa [encP] using hi
  obtain ⟨⟨k, w⟩, hmem, rfl⟩ := List.mem_map.1 he
  have hk' : k = es[i].1 := by simpa [encP] using hk
  subst hk'
  exact ⟨hi', w, rfl, hmem⟩

end pairsHeap

/-- **`pairs` の仕様**: 番地 `ha` の Hash の組が Integer の組 `es`（キーは重ならない）、既定値 `d`、動いている `each` の数 `m` のとき、
`pairs(h)` は、`es` のキーを前から順に見て、まだ残っているキー `k`（値 `v`）ごとに新しい配列 `[k, v]` を作ってキー `v` の組を消し
（`pairsVisit`）、作った配列を順に並べた新しい配列を返す。Hash の組は消した後の組になり、出力は変えない。前提は、組の数が
繰り返しの上限より小さいこと。 -/
theorem pairs_call (kk ha : Nat) (es : List (Int × Int)) (d : Value) (m : Nat) (c : Ctx) (st : St)
    (hh : st.heap[ha]? = some (.hash (encP es) d m)) (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel) :
    table pmMs (kk + 1) "pairs" [.ref "Hash" ha] c st =
      (.ok (.ref "Array" (st.heap.length + (pairsRun es es.length).2.length)),
        { st with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) ++
            (pairsRun es es.length).2.map arrP ++
            [.arr ((List.range (pairsRun es es.length).2.length).map (fun j => .ref "Array" (st.heap.length + j)))] }) := by
  let L := st.heap.length
  have hal : ha < L := (List.getElem?_eq_some_iff.1 hh).1
  let E0 : Env := [("h", Value.ref "Hash" ha)]
  let S0 : St := { st with env := E0 }
  let blk : Block := blockM ["k", "v"] ["k", "v"] (do
    let _ ← dispatch (table pmMs kk) (← var "h") "delete" [← var "v"]
    arrLit [← var "k", ← var "v"])
  let HP := pairsHeap st.heap ha es d (m + 1)
  let I : Nat → List Value → St → Prop := fun i acc s =>
    s.env = E0 ∧ s.frames = st.frames ∧ s.out = st.out ∧ s.heap = HP i ∧
      acc = (List.range (pairsRun es i).2.length).map (fun j => .ref "Array" (L + j))
  have hstep : ∀ i (hi : i < (encP es).length) acc s es' e, I i acc s → hashGet s.heap ha = some (es', d, m + 1) →
      e ∈ es' → e.1 = (encP es)[i].1 →
      ∃ v s', blk.run [e.1, e.2] c s = (.ok v, s') ∧ isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es'', hashGet s'.heap ha = some (es'', d, m + 1) → es''.length ≤ es'.length := by
    intro i hi acc s es' e hI hg he hk
    obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
    rw [hsh, pairsHeap_hashGet hal] at hg
    cases hg
    obtain ⟨hi', w, rfl, hmem⟩ := pairs_entry hi he hk
    have hrun := pairsRun_hit hnd hi' hmem
    let s1 : St := { s with env := ("v", .int w) :: ("k", .int es[i].1) :: E0 }
    have hg1 : hashGet s1.heap ha = some (encP (pairsRun es i).1, d, m + 1) := by simp [s1, hsh, HP, pairsHeap_hashGet hal]
    have hdel := hash_delete_int (table pmMs kk) c hg1 w
    refine ⟨.ref "Array" (L + (pairsRun es i).2.length), { s with heap := HP (i + 1) }, ?_, rfl, ?_, ?_⟩
    · simp only [blk, Block.run, blockM, blockO]
      simp [bindParams, Env.set, hse, E0, RubyM.bind_run, var_run, List.lookup, Env.lookup]
      simp only [s1, E0] at hdel
      rw [hdel]
      have hset := pairsHeap_set (es := es) (d := d) hal (m + 1) (m + 1) i
        ((pairsRun es i).1.filter (fun e => e.1 ≠ w)) [arrP (es[i].1, w)]
      rw [List.set_append_left _ _ (by simp [pairsHeap_length]; omega)] at hset
      simp [bindO, St.setHeap, arrLit, allocO, handleO, excO, restoreVars, List.lookup, hsh, hashErase_encP,
        pairsHeap_length, HP, L]
      simpa [HP, pairsHeap, hrun, arrP] using hset
    · refine ⟨hse, hsf, hso, rfl, ?_⟩
      rw [hacc, hrun]
      simp [List.range_succ]
    · intro es'' hg''
      simp only [HP, pairsHeap_hashGet hal, Option.some.injEq, Prod.mk.injEq] at hg''
      rw [← hg''.1, hrun]
      simpa [encP] using List.length_filter_le _ _
  have hskip : ∀ i (hi : i < (encP es).length) acc s es', I i acc s → hashGet s.heap ha = some (es', d, m + 1) →
      (encP es)[i].1 ∉ es'.map Prod.fst → I (i + 1) acc s := by
    intro i hi acc s es' hI hg hnm
    obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
    rw [hsh, pairsHeap_hashGet hal] at hg
    cases hg
    have hrun := pairsRun_miss hi hnm
    exact ⟨hse, hsf, hso, by rw [hsh]; simp only [HP, pairsHeap, hrun], by rw [hacc, hrun]⟩
  have hp0 : S0.heap[ha]? = some (.hash (encP es) d m) := hh
  have hI0 : I 0 [] (hashIterSet (· + 1) ha S0) := by
    refine ⟨by simp [hashIterSet, hp0, St.setHeap, S0], by simp [hashIterSet, hp0, St.setHeap, S0],
      by simp [hashIterSet, hp0, St.setHeap, S0], ?_, by simp [pairsRun]⟩
    simp [hashIterSet, hp0, St.setHeap, S0, HP, pairsHeap, pairsRun]
  obtain ⟨acc, s', hI, hmap⟩ := map_hash_key_acc (mode := c.mode) (blk := fun ws s => blk.run ws c s) (bound := c.fuel)
    (encP_nodup hnd) I (hashGet_of_eq hp0)
    (fun i acc s hI => ⟨_, by rw [hI.2.2.2.1]; exact pairsHeap_hashGet hal _ i, encP_sublist (pairsRun_sublist es i)⟩)
    hstep hskip (by simpa [encP] using hfuel) hI0
  obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
  have hlen : (encP es).length = es.length := by simp [encP]
  rw [hlen] at hsh hacc
  have hb : denote (table pmMs kk) HashMapDelete.«pairs».body c { st with env := HashMapDelete.«pairs».params.zip [.ref "Hash" ha] } =
      (.ok (.ref "Array" s'.heap.length), hashIterSet (· - 1) ha { s' with heap := s'.heap ++ [.arr acc] }) := by
    have hsend : sendBlock (table pmMs kk) (.ref "Hash" ha) "map" [] blk c S0 =
        (.ok (.ref "Array" s'.heap.length), hashIterSet (· - 1) ha { s' with heap := s'.heap ++ [.arr acc] }) := by
      rw [sendBlock_hash]; exact hmap
    rw [HashMapDelete.Code.«pairs_eq»]
    simp only [HashMapDelete.Code.«pairs», RubyM.bind_run, var_run]
    exact hsend
  rw [table_call (by rfl) rfl hb]
  have hq : (s'.heap ++ [.arr acc])[ha]? = some (.hash (encP (pairsRun es es.length).1) d (m + 1)) := by
    have := pairsHeap_hashGet (es := es) (d := d) hal (m + 1) es.length
    rw [List.getElem?_append_left (by rw [hsh]; simp [HP, pairsHeap_length]; omega), hsh]
    simp only [hashGet] at this
    split at this <;> simp_all [HP]
  simp only [hashIterSet, hq, St.setHeap]
  rw [hsh, hacc, pairsHeap_set hal]
  simp [hso, L, HP, pairsHeap_length]

/-- **`pair_keys` の仕様**: 引数が1つのブロックの版。`pairs` と同じ前提で、`pair_keys(h)` は `pairs(h)` が出す組のキーを順に並べた
新しい配列を返す。組の配列 `[k, v]` は繰り返し（Enumerable の本体の `each`）が作るので、ヒープは `pairs(h)` と同じになる。 -/
theorem pair_keys_call (kk ha : Nat) (es : List (Int × Int)) (d : Value) (m : Nat) (c : Ctx) (st : St)
    (hh : st.heap[ha]? = some (.hash (encP es) d m)) (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel) :
    table pkMs (kk + 1) "pair_keys" [.ref "Hash" ha] c st =
      (.ok (.ref "Array" (st.heap.length + (pairsRun es es.length).2.length)),
        { st with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) ++
            (pairsRun es es.length).2.map arrP ++
            [.arr ((pairsRun es es.length).2.map (fun p => .int p.1))] }) := by
  let L := st.heap.length
  have hal : ha < L := (List.getElem?_eq_some_iff.1 hh).1
  let E0 : Env := [("h", Value.ref "Hash" ha)]
  let S0 : St := { st with env := E0 }
  let blk : Block := blockM ["e"] ["e"] (do
    let _ ← dispatch (table pkMs kk) (← var "h") "delete" [← dispatch (table pkMs kk) (← var "e") "[]" [← lit 1]]
    dispatch (table pkMs kk) (← var "e") "[]" [← lit 0])
  let HP := pairsHeap st.heap ha es d (m + 1)
  let I : Nat → List Value → St → Prop := fun i acc s =>
    s.env = E0 ∧ s.frames = st.frames ∧ s.out = st.out ∧ s.heap = HP i ∧
      acc = (pairsRun es i).2.map (fun p => .int p.1)
  have hf0 : Fits c.mode 0 := fits_of_nonneg (by decide) (by decide)
  have hf1 : Fits c.mode 1 := fits_of_nonneg (by decide) (by decide)
  have hstep : ∀ i (hi : i < (encP es).length) acc s es' e, I i acc s → hashGet s.heap ha = some (es', d, m + 1) →
      e ∈ es' → e.1 = (encP es)[i].1 →
      ∃ v s', blk.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [e.1, e.2]] } = (.ok v, s') ∧
        isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es'', hashGet s'.heap ha = some (es'', d, m + 1) → es''.length ≤ es'.length := by
    intro i hi acc s es' e hI hg he hk
    obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
    rw [hsh, pairsHeap_hashGet hal] at hg
    cases hg
    obtain ⟨hi', w, rfl, hmem⟩ := pairs_entry hi he hk
    have hrun := pairsRun_hit hnd hi' hmem
    let P := s.heap.length
    let s1 : St := { s with env := ("e", .ref "Array" P) :: E0, heap := s.heap ++ [.arr [.int es[i].1, .int w]] }
    have ha1 : arrGet s1.heap P = some [.int es[i].1, .int w] := by simp [s1, arrGet, P]
    have hx1 := dispatch_arr_get1 (table pkMs kk) (c := c) ha1
    have hg1 : hashGet s1.heap ha = some (encP (pairsRun es i).1, d, m + 1) := by
      have := pairsHeap_hashGet (es := es) (d := d) hal (m + 1) i
      simp only [hashGet] at this ⊢
      rw [List.getElem?_append_left (by rw [hsh]; simp [HP, pairsHeap_length]; omega), hsh]
      exact this
    have hdel := hash_delete_int (table pkMs kk) c hg1 w
    let s2 : St := s1.setHeap ha (.hash (hashErase (encP (pairsRun es i).1) (.int w)) d (m + 1))
    have ha2 : arrGet s2.heap P = some [.int es[i].1, .int w] := by
      have hne : ha ≠ s.heap.length := by rw [hsh]; simp [HP, pairsHeap_length]; omega
      simp only [s2, s1, St.setHeap, arrGet, P]
      rw [List.getElem?_set_ne hne]
      simp
    have hx0 := dispatch_arr_get0 (table pkMs kk) (c := c) ha2
    refine ⟨.int es[i].1, { s with heap := HP (i + 1) }, ?_, rfl, ?_, ?_⟩
    · simp only [blk, Block.run, blockM, blockO]
      simp [bindParams, Env.set, hse, E0, RubyM.bind_run, var_run, List.lookup, Env.lookup, lit_run hf1, lit_run hf0]
      simp only [s1, E0, P] at hx1 hdel
      rw [hx1]
      simp only [bindO]
      rw [hdel]
      simp only [s2, s1, E0, P, St.setHeap] at hx0
      simp only [St.setHeap, List.lookup, show ("e" == "e") = true from rfl]
      rw [hx0]
      have hset := pairsHeap_set (es := es) (d := d) hal (m + 1) (m + 1) i
        ((pairsRun es i).1.filter (fun e => e.1 ≠ w)) [arrP (es[i].1, w)]
      simp [handleO, excO, restoreVars, List.lookup, hsh, hashErase_encP]
      simpa [HP, pairsHeap, hrun, arrP] using hset
    · refine ⟨hse, hsf, hso, rfl, ?_⟩
      rw [hacc, hrun]
      simp
    · intro es'' hg''
      simp only [HP, pairsHeap_hashGet hal, Option.some.injEq, Prod.mk.injEq] at hg''
      rw [← hg''.1, hrun]
      simpa [encP] using List.length_filter_le _ _
  have hskip : ∀ i (hi : i < (encP es).length) acc s es', I i acc s → hashGet s.heap ha = some (es', d, m + 1) →
      (encP es)[i].1 ∉ es'.map Prod.fst → I (i + 1) acc s := by
    intro i hi acc s es' hI hg hnm
    obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
    rw [hsh, pairsHeap_hashGet hal] at hg
    cases hg
    have hrun := pairsRun_miss hi hnm
    exact ⟨hse, hsf, hso, by rw [hsh]; simp only [HP, pairsHeap, hrun], by rw [hacc, hrun]⟩
  have hp0 : S0.heap[ha]? = some (.hash (encP es) d m) := hh
  have hI0 : I 0 [] (hashIterSet (· + 1) ha S0) := by
    refine ⟨by simp [hashIterSet, hp0, St.setHeap, S0], by simp [hashIterSet, hp0, St.setHeap, S0],
      by simp [hashIterSet, hp0, St.setHeap, S0], ?_, by simp [pairsRun]⟩
    simp [hashIterSet, hp0, St.setHeap, S0, HP, pairsHeap, pairsRun]
  obtain ⟨acc, s', hI, hmap⟩ := map_assoc_hash_key_acc (mode := c.mode) (blk := fun ws s => blk.run ws c s)
    (bound := c.fuel) (encP_nodup hnd) I (hashGet_of_eq hp0)
    (fun i acc s hI => ⟨_, by rw [hI.2.2.2.1]; exact pairsHeap_hashGet hal _ i, encP_sublist (pairsRun_sublist es i)⟩)
    hstep hskip (by simpa [encP] using hfuel) hI0
  obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
  have hlen : (encP es).length = es.length := by simp [encP]
  rw [hlen] at hsh hacc
  have hb : denote (table pkMs kk) HashMapDelete.«pair_keys».body c
      { st with env := HashMapDelete.«pair_keys».params.zip [.ref "Hash" ha] } =
      (.ok (.ref "Array" s'.heap.length), hashIterSet (· - 1) ha { s' with heap := s'.heap ++ [.arr acc] }) := by
    have hsend : sendBlock (table pkMs kk) (.ref "Hash" ha) "map" [] blk c S0 =
        (.ok (.ref "Array" s'.heap.length), hashIterSet (· - 1) ha { s' with heap := s'.heap ++ [.arr acc] }) := by
      rw [sendBlock_hash_map_assoc]; exact hmap
    rw [HashMapDelete.Code.«pair_keys_eq»]
    simp only [HashMapDelete.Code.«pair_keys», RubyM.bind_run, var_run]
    exact hsend
  rw [table_call (by rfl) rfl hb]
  have hq : (s'.heap ++ [.arr acc])[ha]? = some (.hash (encP (pairsRun es es.length).1) d (m + 1)) := by
    have := pairsHeap_hashGet (es := es) (d := d) hal (m + 1) es.length
    rw [List.getElem?_append_left (by rw [hsh]; simp [HP, pairsHeap_length]; omega), hsh]
    simp only [hashGet] at this
    split at this <;> simp_all [HP]
  simp only [hashIterSet, hq, St.setHeap]
  rw [hsh, hacc, pairsHeap_set hal]
  simp [hso, HP, pairsHeap_length]

/-!
### 組を消しながら数える・足す `pair_count`・`pair_sum`

`h.count { |k, v| h.delete(v); true }` と `h.sum { |k, v| h.delete(v); k }`。どちらも `pairs` と同じ組を渡し（`pairsVisit`）、
新しい配列を作らないので、ヒープは Hash の組だけが変わる。
-/

/-- hash_map_delete.rb の `pair_count` だけのメソッド表。 -/
def pcMs : Methods := [HashMapDelete.«pair_count»]

/-- hash_map_delete.rb の `pair_sum` だけのメソッド表。 -/
def psMs : Methods := [HashMapDelete.«pair_sum»]

/-- `i` 個のキーを見たあとのヒープ（配列を作らない版）: 番地 `ha` の Hash だけが残る組になる。 -/
def pairsHashHeap (H : Heap) (ha : Nat) (es : List (Int × Int)) (d : Value) (n i : Nat) : Heap :=
  H.set ha (.hash (encP (pairsRun es i).1) d n)

theorem pairsHashHeap_hashGet {H : Heap} {ha : Nat} {es : List (Int × Int)} {d : Value} (hal : ha < H.length) (n i : Nat) :
    hashGet (pairsHashHeap H ha es d n i) ha = some (encP (pairsRun es i).1, d, n) := by
  simp only [pairsHashHeap, hashGet]
  rw [List.getElem?_set_self hal]

/-- `pair_count`・`pair_sum` の繰り返しの1回: 組 `(es[i].1, w)` が残っていれば、ブロックは キー `w` の組を消し、`tail` の値を返す。
`tail` は環境 `v`・`k` を読むだけで状態を変えないとする。 -/
theorem pairs_count_step (call : Callee) (c : Ctx) (st : St) {ha : Nat} {es : List (Int × Int)} {d : Value} {m : Nat}
    (hal : ha < st.heap.length) (hnd : (es.map Prod.fst).Nodup) (tail : RubyM Value) (out : Int → Int → Value)
    (htail : ∀ (k w : Int) (s : St), List.lookup "k" s.env = some (.int k) → List.lookup "v" s.env = some (.int w) →
      tail c s = (.ok (out k w), s))
    (i : Nat) (hi' : i < es.length) (w : Int) (hmem : (es[i].1, w) ∈ (pairsRun es i).1) (s : St)
    (hse : s.env = [("h", Value.ref "Hash" ha)]) (hsh : s.heap = pairsHashHeap st.heap ha es d (m + 1) i)
    (hdel : ∀ (s' : St) (x : Int), hashGet s'.heap ha = some (encP (pairsRun es i).1, d, m + 1) →
      dispatch call (.ref "Hash" ha) "delete" [.int x] c s' =
        (.ok ((hashLookup (encP (pairsRun es i).1) (.int x)).getD .nil),
          s'.setHeap ha (.hash (hashErase (encP (pairsRun es i).1) (.int x)) d (m + 1)))) :
    (blockM ["k", "v"] ["k", "v"] (do
        let _ ← dispatch call (← var "h") "delete" [← var "v"]
        tail)).run [.int es[i].1, .int w] c s =
      (.ok (out es[i].1 w), { s with heap := pairsHashHeap st.heap ha es d (m + 1) (i + 1) }) := by
  have hrun := pairsRun_hit hnd hi' hmem
  let s1 : St := { s with env := ("v", .int w) :: ("k", .int es[i].1) :: [("h", Value.ref "Hash" ha)] }
  have hg1 : hashGet s1.heap ha = some (encP (pairsRun es i).1, d, m + 1) := by
    simp [s1, hsh, pairsHashHeap_hashGet hal]
  have hd := hdel s1 w hg1
  let s2 : St := s1.setHeap ha (.hash (hashErase (encP (pairsRun es i).1) (.int w)) d (m + 1))
  have ht := htail es[i].1 w s2 (by simp [s2, s1, St.setHeap, Env.lookup, List.lookup])
    (by simp [s2, s1, St.setHeap, Env.lookup, List.lookup])
  simp only [Block.run, blockM, blockO]
  simp [bindParams, Env.set, hse, RubyM.bind_run, var_run, List.lookup, Env.lookup]
  simp only [s1] at hd
  rw [hd]
  simp only [bindO]
  simp only [s2, s1] at ht
  rw [ht]
  simp [handleO, excO, restoreVars, List.lookup, St.setHeap, hsh, pairsHashHeap, hrun, hashErase_encP]

/-- `pair_count`・`pair_sum` の繰り返しの不変条件をまとめたもの: 環境・フレーム・出力は変えず、ヒープは `pairsHashHeap`、集めた値は
出した組に `out` を当てたもの。 -/
theorem pairs_count_loop (call : Callee) (c : Ctx) (st : St) {ha : Nat} {es : List (Int × Int)} {d : Value} {m : Nat}
    (hh : st.heap[ha]? = some (.hash (encP es) d m)) (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel)
    (tail : RubyM Value) (out : Int → Int → Value) (hout : ∀ k w, isSkipMark (out k w) = false)
    (htail : ∀ (k w : Int) (s : St), List.lookup "k" s.env = some (.int k) → List.lookup "v" s.env = some (.int w) →
      tail c s = (.ok (out k w), s))
    (hdel : ∀ (s' : St) (es' : List (Value × Value)) (x : Int), hashGet s'.heap ha = some (es', d, m + 1) →
      dispatch call (.ref "Hash" ha) "delete" [.int x] c s' =
        (.ok ((hashLookup es' (.int x)).getD .nil), s'.setHeap ha (.hash (hashErase es' (.int x)) d (m + 1))))
    (k : List Value → St → Outcome Value) :
    ∃ s', s'.env = [("h", Value.ref "Hash" ha)] ∧ s'.frames = st.frames ∧ s'.out = st.out ∧
      s'.heap = pairsHashHeap st.heap ha es d (m + 1) es.length ∧
      hashIterO (hashEntryBlk (fun ws s => (blockM ["k", "v"] ["k", "v"] (do
          let _ ← dispatch call (← var "h") "delete" [← var "v"]
          tail)).run ws c s) ha) c.fuel ha k { st with env := [("h", Value.ref "Hash" ha)] } =
        ((k ((pairsRun es es.length).2.map (fun p => out p.1 p.2)) s').1,
          hashIterSet (· - 1) ha (k ((pairsRun es es.length).2.map (fun p => out p.1 p.2)) s').2) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 hh).1
  let E0 : Env := [("h", Value.ref "Hash" ha)]
  let HP := pairsHashHeap st.heap ha es d (m + 1)
  let I : Nat → List Value → St → Prop := fun i acc s =>
    s.env = E0 ∧ s.frames = st.frames ∧ s.out = st.out ∧ s.heap = HP i ∧
      acc = (pairsRun es i).2.map (fun p => out p.1 p.2)
  have hlen : (encP es).length = es.length := by simp [encP]
  have hh0 : hashGet ({ st with env := E0 } : St).heap ha = some (encP es, d, m) := hashGet_of_eq hh
  obtain ⟨acc, s', hI, hrun⟩ := hashIterO_key_acc (k := k) (bound := c.fuel)
    (blk := fun ws s => (blockM ["k", "v"] ["k", "v"] (do
      let _ ← dispatch call (← var "h") "delete" [← var "v"]
      tail)).run ws c s) (encP_nodup hnd) I hh0
    (fun i acc s hI => ⟨_, by rw [hI.2.2.2.1]; exact pairsHashHeap_hashGet hal _ i, encP_sublist (pairsRun_sublist es i)⟩)
    (by
      intro i hi acc s es' e hI hg he hke
      obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
      rw [hsh, pairsHashHeap_hashGet hal] at hg
      cases hg
      obtain ⟨hi', w, rfl, hmem⟩ := pairs_entry hi he hke
      have hrun := pairsRun_hit hnd hi' hmem
      refine ⟨out es[i].1 w, { s with heap := HP (i + 1) },
        pairs_count_step call c st hal hnd tail out htail i hi' w hmem s hse hsh (fun s' x hg => hdel s' _ x hg),
        hout _ _, ⟨hse, hsf, hso, rfl, by rw [hacc, hrun]; simp⟩, ?_⟩
      intro es'' hg''
      simp only [HP, pairsHashHeap_hashGet hal, Option.some.injEq, Prod.mk.injEq] at hg''
      rw [← hg''.1, hrun]
      simpa [encP] using List.length_filter_le _ _)
    (by
      intro i hi acc s es' hI hg hnm
      obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
      rw [hsh, pairsHashHeap_hashGet hal] at hg
      cases hg
      have hrun := pairsRun_miss hi hnm
      exact ⟨hse, hsf, hso, by rw [hsh]; simp only [HP, pairsHashHeap, hrun], by rw [hacc, hrun]⟩)
    (by simpa [encP] using hfuel)
    (by
      refine ⟨by simp [hashIterSet, hh, St.setHeap, E0], by simp [hashIterSet, hh, St.setHeap],
        by simp [hashIterSet, hh, St.setHeap], ?_, by simp [pairsRun]⟩
      simp [hashIterSet, hh, St.setHeap, HP, pairsHashHeap, pairsRun])
  obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
  rw [hlen] at hsh hacc
  exact ⟨s', hse, hsf, hso, hsh, by rw [hrun, hacc]⟩

/-- `pair_count`・`pair_sum` のヒープの最後: 繰り返しを終えて `each` の数を戻すと、番地 `ha` の Hash は残る組と始めの数 `m`。 -/
theorem pairsHashHeap_done {H : Heap} {ha : Nat} {es : List (Int × Int)} {d : Value} {m : Nat} (hal : ha < H.length)
    (s : St) (hsh : s.heap = pairsHashHeap H ha es d (m + 1) es.length) :
    hashIterSet (· - 1) ha s = { s with heap := H.set ha (.hash (encP (pairsRun es es.length).1) d m) } := by
  have hq : s.heap[ha]? = some (.hash (encP (pairsRun es es.length).1) d (m + 1)) := by
    rw [hsh]; simp [pairsHashHeap, List.getElem?_set_self hal]
  simp only [hashIterSet, hq, St.setHeap]
  rw [hsh]
  simp [pairsHashHeap]

/-- **`pair_count` の仕様**: `pairs` と同じ前提で、`pair_count(h)` は `pairs(h)` が出す組の数を返し、Hash の組を同じように消す。 -/
theorem pair_count_call (kk ha : Nat) (es : List (Int × Int)) (d : Value) (m : Nat) (c : Ctx) (st : St)
    (hh : st.heap[ha]? = some (.hash (encP es) d m)) (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel) :
    table pcMs (kk + 1) "pair_count" [.ref "Hash" ha] c st =
      (.ok (.int (pairsRun es es.length).2.length),
        { st with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) }) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 hh).1
  obtain ⟨s', hse, hsf, hso, hsh, hrun⟩ := pairs_count_loop (table pcMs kk) c st hh hnd hfuel (pure (.bool true))
    (fun _ _ => .bool true) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun s' es' x hg => hash_delete_int (table pcMs kk) c hg x) countTruthy
  have hb : denote (table pcMs kk) HashMapDelete.«pair_count».body c
      { st with env := HashMapDelete.«pair_count».params.zip [.ref "Hash" ha] } =
      (.ok (.int (pairsRun es es.length).2.length),
        { s' with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) }) := by
    have hsend : sendBlock (table pcMs kk) (.ref "Hash" ha) "count" [] (blockM ["k", "v"] ["k", "v"] (do
        let _ ← dispatch (table pcMs kk) (← var "h") "delete" [← var "v"]
        pure (.bool true))) c { st with env := [("h", Value.ref "Hash" ha)] } =
        (.ok (.int (pairsRun es es.length).2.length),
          { s' with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) }) := by
      rw [sendBlock_hash]
      simp only [blockSendO]
      rw [hrun]
      simp [countTruthy, Function.comp_def, Value.truthy, pairsHashHeap_done hal s' hsh]
    rw [HashMapDelete.Code.«pair_count_eq»]
    simp only [HashMapDelete.Code.«pair_count», RubyM.bind_run, var_run]
    exact hsend
  rw [table_call (by rfl) rfl hb]
  simp [hso, hsf]

/-- **`pair_sum` の仕様**: `pairs` と同じ前提で、`pair_sum(h)` は `pairs(h)` が出す組のキーの和を返し、Hash の組を同じように消す。
Spinel モードでは、途中の和が 64 ビットに収まることを前提にする（CRuby モードでは `Fits` はいつも成り立つ）。 -/
theorem pair_sum_call (kk ha : Nat) (es : List (Int × Int)) (d : Value) (m : Nat) (c : Ctx) (st : St)
    (hh : st.heap[ha]? = some (.hash (encP es) d m)) (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel)
    (hfit : ∀ i, Fits c.mode (0 + (((pairsRun es es.length).2.map Prod.fst).take i).sum)) :
    table psMs (kk + 1) "pair_sum" [.ref "Hash" ha] c st =
      (.ok (.int ((pairsRun es es.length).2.map Prod.fst).sum),
        { st with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) }) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 hh).1
  have hall := fun K => pairs_count_loop (table psMs kk) c st hh hnd hfuel (var "k")
    (fun k _ => .int k) (fun _ _ => rfl)
    (fun k w s hk _ => by simp [var_run, Env.lookup, hk])
    (fun s' es' x hg => hash_delete_int (table psMs kk) c hg x) K
  obtain ⟨s', hse, hsf, hso, hsh, hrun⟩ := hall (blockSumO c.mode (.int 0))
  obtain ⟨_, _, _, _, _, h1⟩ := hall (fun _ s => (.ok .nil, s))
  obtain ⟨_, _, _, _, _, h2⟩ := hall (fun _ s => (.ok (.int 0), s))
  have hsum := sumInts_ints (mode := c.mode) 0 ((pairsRun es es.length).2.map Prod.fst) hfit
  have hsum' := hsum
  simp only [ints, List.map_map, Function.comp_def] at hsum'
  have hb : denote (table psMs kk) HashMapDelete.«pair_sum».body c
      { st with env := HashMapDelete.«pair_sum».params.zip [.ref "Hash" ha] } =
      (.ok (.int ((pairsRun es es.length).2.map Prod.fst).sum),
        { s' with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) }) := by
    have hsend : sendBlock (table psMs kk) (.ref "Hash" ha) "sum" [] (blockM ["k", "v"] ["k", "v"] (do
        let _ ← dispatch (table psMs kk) (← var "h") "delete" [← var "v"]
        var "k")) c { st with env := [("h", Value.ref "Hash" ha)] } =
        (.ok (.int ((pairsRun es es.length).2.map Prod.fst).sum),
          { s' with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) }) := by
      rw [sendBlock_hash]
      simp only [blockSendO]
      rw [hashSumIterO_eq (by rw [h1]) (by rw [h2]) (by rw [hrun]; simp [blockSumO, hsum']), hrun]
      simp [blockSumO, hsum', pairsHashHeap_done hal s' hsh]
    rw [HashMapDelete.Code.«pair_sum_eq»]
    simp only [HashMapDelete.Code.«pair_sum», RubyM.bind_run, var_run]
    exact hsend
  rw [table_call (by rfl) rfl hb]
  simp [hso]

/-!
### 組を分解するブロック `|(k, v)|` の `pairs_m`

`h.map { |(k, v)| h.delete(v); [k, v] }`。ブロックの引数は1つなので、繰り返し（Enumerable の本体の `each`）が組の新しい配列
`[k, v]` を作って渡し、ブロックはそれを多重代入で `k`・`v` に分ける（`masgnM_vars_arr`）。渡す組と消す組は `pairs` と同じで、
ヒープには組ごとに、渡した配列と作った配列の2つが並ぶ。
-/

/-- hash_map_delete.rb の `pairs_m` だけのメソッド表。 -/
def pmmMs : Methods := [HashMapDelete.«pairs_m»]

/-- `pairs_m` の `i` 個のキーを見たあとのヒープ: 番地 `ha` の Hash は残る組で、末尾に出した組ごとに配列が2つ（渡した組と作った組）並ぶ。 -/
def pairsHeapM (H : Heap) (ha : Nat) (es : List (Int × Int)) (d : Value) (n i : Nat) : Heap :=
  H.set ha (.hash (encP (pairsRun es i).1) d n) ++ (pairsRun es i).2.flatMap (fun p => [arrP p, arrP p])

section pairsHeapM
variable {H : Heap} {ha : Nat} {es : List (Int × Int)} {d : Value}

theorem pairsHeapM_hashGet (hal : ha < H.length) (n i : Nat) :
    hashGet (pairsHeapM H ha es d n i) ha = some (encP (pairsRun es i).1, d, n) := by
  simp only [pairsHeapM, hashGet]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_set_self hal]

theorem flat2_length (l : List (Int × Int)) : (l.flatMap (fun p => [arrP p, arrP p])).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega

theorem pairsHeapM_length (n i : Nat) :
    (pairsHeapM H ha es d n i).length = H.length + 2 * (pairsRun es i).2.length := by
  simp only [pairsHeapM, List.length_append, List.length_set, flat2_length]

theorem pairsHeapM_set (hal : ha < H.length) (n n' i : Nat) (cur : List (Int × Int)) (X : Heap) :
    (pairsHeapM H ha es d n i ++ X).set ha (.hash (encP cur) d n') =
      H.set ha (.hash (encP cur) d n') ++ (pairsRun es i).2.flatMap (fun p => [arrP p, arrP p]) ++ X := by
  simp only [pairsHeapM, List.append_assoc]
  rw [List.set_append_left _ _ (by simp; omega), List.set_set]

end pairsHeapM

/-- **`pairs_m` の仕様**: `pairs` と同じ前提で、`pairs_m(h)` は `pairs(h)` と同じ組を同じ順に並べた新しい配列を返し、Hash の組を同じように
消す。組ごとに、繰り返しが渡す配列と、ブロックが作る配列がヒープの末尾に並び、返す配列は後者を指す。 -/
theorem pairs_m_call (kk ha : Nat) (es : List (Int × Int)) (d : Value) (m : Nat) (c : Ctx) (st : St)
    (hh : st.heap[ha]? = some (.hash (encP es) d m)) (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel) :
    table pmmMs (kk + 1) "pairs_m" [.ref "Hash" ha] c st =
      (.ok (.ref "Array" (st.heap.length + 2 * (pairsRun es es.length).2.length)),
        { st with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) ++
            (pairsRun es es.length).2.flatMap (fun p => [arrP p, arrP p]) ++
            [.arr ((List.range (pairsRun es es.length).2.length).map
              (fun j => .ref "Array" (st.heap.length + 2 * j + 1)))] }) := by
  let L := st.heap.length
  have hal : ha < L := (List.getElem?_eq_some_iff.1 hh).1
  let E0 : Env := [("h", Value.ref "Hash" ha)]
  let S0 : St := { st with env := E0 }
  let blk : Block := blockM ["%d0"] ["k", "v", "%d0"] (do
    let _ ← masgnM [(.var "k"), (.var "v")] [← var "%d0"]
    let _ ← dispatch (table pmmMs kk) (← var "h") "delete" [← var "v"]
    arrLit [← var "k", ← var "v"])
  let HP := pairsHeapM st.heap ha es d (m + 1)
  let I : Nat → List Value → St → Prop := fun i acc s =>
    s.env = E0 ∧ s.frames = st.frames ∧ s.out = st.out ∧ s.heap = HP i ∧
      acc = (List.range (pairsRun es i).2.length).map (fun j => .ref "Array" (L + 2 * j + 1))
  have hstep : ∀ i (hi : i < (encP es).length) acc s es' e, I i acc s → hashGet s.heap ha = some (es', d, m + 1) →
      e ∈ es' → e.1 = (encP es)[i].1 →
      ∃ v s', blk.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [e.1, e.2]] } = (.ok v, s') ∧
        isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es'', hashGet s'.heap ha = some (es'', d, m + 1) → es''.length ≤ es'.length := by
    intro i hi acc s es' e hI hg he hk
    obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
    rw [hsh, pairsHeapM_hashGet hal] at hg
    cases hg
    obtain ⟨hi', w, rfl, hmem⟩ := pairs_entry hi he hk
    have hrun := pairsRun_hit hnd hi' hmem
    let P := s.heap.length
    have hP : P = L + 2 * (pairsRun es i).2.length := by simp [P, hsh, HP, pairsHeapM_length, L]
    let s1 : St := { s with env := ("%d0", .ref "Array" P) :: E0, heap := s.heap ++ [.arr [.int es[i].1, .int w]] }
    have ha1 : arrGet s1.heap P = some [.int es[i].1, .int w] := by simp [s1, arrGet, P]
    have hm1 := masgnM_vars_arr ["k", "v"] (c := c) (cls := "Array") ha1
    let s2 : St := { s1 with env := setVars s1.env ["k", "v"] [.int es[i].1, .int w] }
    have hg2 : hashGet s2.heap ha = some (encP (pairsRun es i).1, d, m + 1) := by
      have := pairsHeapM_hashGet (es := es) (d := d) hal (m + 1) i
      simp only [hashGet] at this ⊢
      simp only [s2, s1]
      rw [List.getElem?_append_left (by rw [hsh]; simp [HP, pairsHeapM_length]; omega), hsh]
      exact this
    have hdel := hash_delete_int (table pmmMs kk) c hg2 w
    refine ⟨.ref "Array" (P + 1), { s with heap := HP (i + 1) }, ?_, rfl, ?_, ?_⟩
    · simp only [blk, Block.run, blockM, blockO]
      simp [bindParams, Env.set, hse, E0, RubyM.bind_run, var_run, List.lookup, Env.lookup]
      simp only [s1, E0, P] at hm1
      simp only [List.map] at hm1
      rw [hm1]
      simp only [bindO]
      simp only [s2, s1, E0, P, setVars, Env.set] at hdel
      simp [List.lookup, Env.lookup, setVars, Env.set] at hdel ⊢
      rw [hdel]
      have hset := pairsHeapM_set (es := es) (d := d) hal (m + 1) (m + 1) i
        ((pairsRun es i).1.filter (fun e => e.1 ≠ w)) [arrP (es[i].1, w)]
      simp [St.setHeap, arrLit, allocO, handleO, excO, restoreVars, List.lookup, hsh, hashErase_encP,
        pairsHeapM_length, HP, Env.lookup]
      refine ⟨by rw [hP], ?_⟩
      rw [pairsHeapM_set hal]
      simp [pairsHeapM, hrun, arrP]
    · refine ⟨hse, hsf, hso, rfl, ?_⟩
      rw [hacc, hrun, hP]
      simp [List.range_succ]
    · intro es'' hg''
      simp only [HP, pairsHeapM_hashGet hal, Option.some.injEq, Prod.mk.injEq] at hg''
      rw [← hg''.1, hrun]
      simpa [encP] using List.length_filter_le _ _
  have hskip : ∀ i (hi : i < (encP es).length) acc s es', I i acc s → hashGet s.heap ha = some (es', d, m + 1) →
      (encP es)[i].1 ∉ es'.map Prod.fst → I (i + 1) acc s := by
    intro i hi acc s es' hI hg hnm
    obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
    rw [hsh, pairsHeapM_hashGet hal] at hg
    cases hg
    have hrun := pairsRun_miss hi hnm
    exact ⟨hse, hsf, hso, by rw [hsh]; simp only [HP, pairsHeapM, hrun], by rw [hacc, hrun]⟩
  have hp0 : S0.heap[ha]? = some (.hash (encP es) d m) := hh
  have hI0 : I 0 [] (hashIterSet (· + 1) ha S0) := by
    refine ⟨by simp [hashIterSet, hp0, St.setHeap, S0], by simp [hashIterSet, hp0, St.setHeap, S0],
      by simp [hashIterSet, hp0, St.setHeap, S0], ?_, by simp [pairsRun]⟩
    simp [hashIterSet, hp0, St.setHeap, S0, HP, pairsHeapM, pairsRun]
  obtain ⟨acc, s', hI, hmap⟩ := map_assoc_hash_key_acc (mode := c.mode) (blk := fun ws s => blk.run ws c s)
    (bound := c.fuel) (encP_nodup hnd) I (hashGet_of_eq hp0)
    (fun i acc s hI => ⟨_, by rw [hI.2.2.2.1]; exact pairsHeapM_hashGet hal _ i, encP_sublist (pairsRun_sublist es i)⟩)
    hstep hskip (by simpa [encP] using hfuel) hI0
  obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
  have hlen : (encP es).length = es.length := by simp [encP]
  rw [hlen] at hsh hacc
  have hb : denote (table pmmMs kk) HashMapDelete.«pairs_m».body c
      { st with env := HashMapDelete.«pairs_m».params.zip [.ref "Hash" ha] } =
      (.ok (.ref "Array" s'.heap.length), hashIterSet (· - 1) ha { s' with heap := s'.heap ++ [.arr acc] }) := by
    have hsend : sendBlock (table pmmMs kk) (.ref "Hash" ha) "map" [] blk c S0 =
        (.ok (.ref "Array" s'.heap.length), hashIterSet (· - 1) ha { s' with heap := s'.heap ++ [.arr acc] }) := by
      rw [sendBlock_hash_map_assoc]; exact hmap
    rw [HashMapDelete.Code.«pairs_m_eq»]
    simp only [HashMapDelete.Code.«pairs_m», RubyM.bind_run, var_run]
    exact hsend
  rw [table_call (by rfl) rfl hb]
  have hq : (s'.heap ++ [.arr acc])[ha]? = some (.hash (encP (pairsRun es es.length).1) d (m + 1)) := by
    have := pairsHeapM_hashGet (es := es) (d := d) hal (m + 1) es.length
    rw [List.getElem?_append_left (by rw [hsh]; simp [HP, pairsHeapM_length]; omega), hsh]
    simp only [hashGet] at this
    split at this <;> simp_all [HP]
  simp only [hashIterSet, hq, St.setHeap]
  rw [hsh, hacc, pairsHeapM_set hal]
  simp [hso, HP, pairsHeapM_length, L]

/-!
### 組を分解するブロックで数える・足す `pair_count_m`・`pair_sum_m`

`h.count { |(k, v)| h.delete(v); true }` と `h.sum { |(k, v)| h.delete(v); k }`。ブロックの引数は1つなので、`pairs_m` と同じく
繰り返し（Enumerable の本体の `each`）が組の新しい配列 `[k, v]` を作って渡す（`%count_assoc`・`%sum_assoc`）。ブロックは新しい
配列を作らないので、ヒープは `pair_keys` と同じ `pairsHeap`（組ごとに渡した配列が1つ）になる。
-/

/-- hash_map_delete.rb の `pair_count_m` だけのメソッド表。 -/
def pcmMs : Methods := [HashMapDelete.«pair_count_m»]

/-- hash_map_delete.rb の `pair_sum_m` だけのメソッド表。 -/
def psmMs : Methods := [HashMapDelete.«pair_sum_m»]

/-- `pair_count_m`・`pair_sum_m` の繰り返しの不変条件をまとめたもの（`pairs_count_loop` の、組の配列を1つ渡す版）: 環境・フレーム・
出力は変えず、ヒープは `pairsHeap`、集めた値は出した組に `out` を当てたもの。`tail` は環境の `k`・`v` を読むだけで状態を変えない。 -/
theorem pairs_m_loop (call : Callee) (c : Ctx) (st : St) {ha : Nat} {es : List (Int × Int)} {d : Value} {m : Nat}
    (hh : st.heap[ha]? = some (.hash (encP es) d m)) (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel)
    (tail : RubyM Value) (out : Int → Int → Value) (hout : ∀ k w, isSkipMark (out k w) = false)
    (htail : ∀ (k w : Int) (s : St), List.lookup "k" s.env = some (.int k) → List.lookup "v" s.env = some (.int w) →
      tail c s = (.ok (out k w), s))
    (k : List Value → St → Outcome Value) :
    ∃ s', s'.env = [("h", Value.ref "Hash" ha)] ∧ s'.frames = st.frames ∧ s'.out = st.out ∧
      s'.heap = pairsHeap st.heap ha es d (m + 1) es.length ∧
      hashIterO (hashAssocBlk (fun ws s => (blockM ["%d0"] ["k", "v", "%d0"] (do
          let _ ← masgnM [(.var "k"), (.var "v")] [← var "%d0"]
          let _ ← dispatch call (← var "h") "delete" [← var "v"]
          tail)).run ws c s) ha) c.fuel ha k { st with env := [("h", Value.ref "Hash" ha)] } =
        ((k ((pairsRun es es.length).2.map (fun p => out p.1 p.2)) s').1,
          hashIterSet (· - 1) ha (k ((pairsRun es es.length).2.map (fun p => out p.1 p.2)) s').2) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 hh).1
  let E0 : Env := [("h", Value.ref "Hash" ha)]
  let S0 : St := { st with env := E0 }
  let blk : Block := blockM ["%d0"] ["k", "v", "%d0"] (do
    let _ ← masgnM [(.var "k"), (.var "v")] [← var "%d0"]
    let _ ← dispatch call (← var "h") "delete" [← var "v"]
    tail)
  let HP := pairsHeap st.heap ha es d (m + 1)
  let I : Nat → List Value → St → Prop := fun i acc s =>
    s.env = E0 ∧ s.frames = st.frames ∧ s.out = st.out ∧ s.heap = HP i ∧
      acc = (pairsRun es i).2.map (fun p => out p.1 p.2)
  have hstep : ∀ i (hi : i < (encP es).length) acc s es' e, I i acc s → hashGet s.heap ha = some (es', d, m + 1) →
      e ∈ es' → e.1 = (encP es)[i].1 →
      ∃ v s', blk.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [e.1, e.2]] } = (.ok v, s') ∧
        isSkipMark v = false ∧ I (i + 1) (acc ++ [v]) s' ∧
        ∀ es'', hashGet s'.heap ha = some (es'', d, m + 1) → es''.length ≤ es'.length := by
    intro i hi acc s es' e hI hg he hk
    obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
    rw [hsh, pairsHeap_hashGet hal] at hg
    cases hg
    obtain ⟨hi', w, rfl, hmem⟩ := pairs_entry hi he hk
    have hrun := pairsRun_hit hnd hi' hmem
    let P := s.heap.length
    let s1 : St := { s with env := ("%d0", .ref "Array" P) :: E0, heap := s.heap ++ [.arr [.int es[i].1, .int w]] }
    have ha1 : arrGet s1.heap P = some [.int es[i].1, .int w] := by simp [s1, arrGet, P]
    have hm1 := masgnM_vars_arr ["k", "v"] (c := c) (cls := "Array") ha1
    let s2 : St := { s1 with env := setVars s1.env ["k", "v"] [.int es[i].1, .int w] }
    have hg2 : hashGet s2.heap ha = some (encP (pairsRun es i).1, d, m + 1) := by
      have := pairsHeap_hashGet (es := es) (d := d) hal (m + 1) i
      simp only [hashGet] at this ⊢
      simp only [s2, s1]
      rw [List.getElem?_append_left (by rw [hsh]; simp [HP, pairsHeap_length]; omega), hsh]
      exact this
    have hdel := hash_delete_int call c hg2 w
    let s3 : St := s2.setHeap ha (.hash (hashErase (encP (pairsRun es i).1) (.int w)) d (m + 1))
    have ht := htail es[i].1 w s3 (by simp [s3, s2, s1, St.setHeap, setVars, Env.set, List.lookup])
      (by simp [s3, s2, s1, St.setHeap, setVars, Env.set, List.lookup])
    refine ⟨out es[i].1 w, { s with heap := HP (i + 1) }, ?_, hout _ _, ?_, ?_⟩
    · simp only [blk, Block.run, blockM, blockO]
      simp [bindParams, Env.set, hse, E0, RubyM.bind_run, var_run, List.lookup, Env.lookup]
      simp only [s1, E0, P] at hm1
      simp only [List.map] at hm1
      rw [hm1]
      simp only [bindO]
      simp only [s2, s1, E0, P, setVars, Env.set] at hdel
      simp [List.lookup, Env.lookup, setVars, Env.set] at hdel ⊢
      rw [hdel]
      simp only [s3, s2, s1, E0, P, setVars, Env.set] at ht
      simp [List.lookup, Env.lookup, setVars, Env.set] at ht ⊢
      rw [ht]
      have hset := pairsHeap_set (es := es) (d := d) hal (m + 1) (m + 1) i
        ((pairsRun es i).1.filter (fun e => e.1 ≠ w)) [arrP (es[i].1, w)]
      simp [handleO, excO, restoreVars, List.lookup, hsh, hashErase_encP, St.setHeap]
      simpa [HP, pairsHeap, hrun, arrP] using hset
    · refine ⟨hse, hsf, hso, rfl, ?_⟩
      rw [hacc, hrun]
      simp
    · intro es'' hg''
      simp only [HP, pairsHeap_hashGet hal, Option.some.injEq, Prod.mk.injEq] at hg''
      rw [← hg''.1, hrun]
      simpa [encP] using List.length_filter_le _ _
  have hskip : ∀ i (hi : i < (encP es).length) acc s es', I i acc s → hashGet s.heap ha = some (es', d, m + 1) →
      (encP es)[i].1 ∉ es'.map Prod.fst → I (i + 1) acc s := by
    intro i hi acc s es' hI hg hnm
    obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
    rw [hsh, pairsHeap_hashGet hal] at hg
    cases hg
    have hrun := pairsRun_miss hi hnm
    exact ⟨hse, hsf, hso, by rw [hsh]; simp only [HP, pairsHeap, hrun], by rw [hacc, hrun]⟩
  have hp0 : S0.heap[ha]? = some (.hash (encP es) d m) := hh
  have hI0 : I 0 [] (hashIterSet (· + 1) ha S0) := by
    refine ⟨by simp [hashIterSet, hp0, St.setHeap, S0], by simp [hashIterSet, hp0, St.setHeap, S0],
      by simp [hashIterSet, hp0, St.setHeap, S0], ?_, by simp [pairsRun]⟩
    simp [hashIterSet, hp0, St.setHeap, S0, HP, pairsHeap, pairsRun]
  obtain ⟨acc, s', hI, hrun⟩ := hashIterO_key_accW (W := hashAssocBlk (fun ws s => blk.run ws c s) ha)
    (F := fun e s => blk.run [.ref "Array" s.heap.length] c { s with heap := s.heap ++ [.arr [e.1, e.2]] })
    (k := k) (bound := c.fuel) (fun ws s e he => by simp [hashAssocBlk, he, allocO, bindO])
    (encP_nodup hnd) I (hashGet_of_eq hp0)
    (fun i acc s hI => ⟨_, by rw [hI.2.2.2.1]; exact pairsHeap_hashGet hal _ i, encP_sublist (pairsRun_sublist es i)⟩)
    hstep hskip (by simpa [encP] using hfuel) hI0
  obtain ⟨hse, hsf, hso, hsh, hacc⟩ := hI
  have hlen : (encP es).length = es.length := by simp [encP]
  rw [hlen] at hsh hacc
  exact ⟨s', hse, hsf, hso, hsh, by rw [hrun, hacc]⟩

/-- `pair_count_m`・`pair_sum_m` のヒープの最後: 繰り返しを終えて `each` の数を戻すと、番地 `ha` の Hash は残る組と始めの数 `m` で、
末尾に渡した組の配列が並ぶ。 -/
theorem pairsHeap_done {H : Heap} {ha : Nat} {es : List (Int × Int)} {d : Value} {m : Nat} (hal : ha < H.length)
    (s : St) (hsh : s.heap = pairsHeap H ha es d (m + 1) es.length) :
    hashIterSet (· - 1) ha s =
      { s with heap := H.set ha (.hash (encP (pairsRun es es.length).1) d m) ++ (pairsRun es es.length).2.map arrP } := by
  have hq : s.heap[ha]? = some (.hash (encP (pairsRun es es.length).1) d (m + 1)) := by
    have := pairsHeap_hashGet (es := es) (d := d) hal (m + 1) es.length
    rw [hsh]; simp only [hashGet] at this; split at this <;> simp_all
  simp only [hashIterSet, hq, St.setHeap]
  rw [hsh]
  have := pairsHeap_set (es := es) (d := d) hal (m + 1) m es.length (pairsRun es es.length).1 []
  simpa using this

/-- **`pair_count_m` の仕様**: 組を分解するブロックの版。`pairs` と同じ前提で、`pair_count_m(h)` は `pair_count(h)` と同じ数を返し、
Hash の組を同じように消す。ヒープの末尾には、繰り返しが渡した組の配列が並ぶ。 -/
theorem pair_count_m_call (kk ha : Nat) (es : List (Int × Int)) (d : Value) (m : Nat) (c : Ctx) (st : St)
    (hh : st.heap[ha]? = some (.hash (encP es) d m)) (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel) :
    table pcmMs (kk + 1) "pair_count_m" [.ref "Hash" ha] c st =
      (.ok (.int (pairsRun es es.length).2.length),
        { st with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) ++
            (pairsRun es es.length).2.map arrP }) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 hh).1
  obtain ⟨s', hse, hsf, hso, hsh, hrun⟩ := pairs_m_loop (table pcmMs kk) c st hh hnd hfuel (pure (.bool true))
    (fun _ _ => .bool true) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) countTruthy
  have hb : denote (table pcmMs kk) HashMapDelete.«pair_count_m».body c
      { st with env := HashMapDelete.«pair_count_m».params.zip [.ref "Hash" ha] } =
      (.ok (.int (pairsRun es es.length).2.length),
        { s' with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) ++
            (pairsRun es es.length).2.map arrP }) := by
    have hsend : sendBlock (table pcmMs kk) (.ref "Hash" ha) "count" [] (blockM ["%d0"] ["k", "v", "%d0"] (do
        let _ ← masgnM [(.var "k"), (.var "v")] [← var "%d0"]
        let _ ← dispatch (table pcmMs kk) (← var "h") "delete" [← var "v"]
        pure (.bool true))) c { st with env := [("h", Value.ref "Hash" ha)] } =
        (.ok (.int (pairsRun es es.length).2.length),
          { s' with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) ++
              (pairsRun es es.length).2.map arrP }) := by
      rw [sendBlock_hash_count_assoc, blockSendO_count_assoc, hrun]
      simp [countTruthy, Function.comp_def, Value.truthy, pairsHeap_done hal s' hsh]
    rw [HashMapDelete.Code.«pair_count_m_eq»]
    simp only [HashMapDelete.Code.«pair_count_m», RubyM.bind_run, var_run]
    exact hsend
  rw [table_call (by rfl) rfl hb]
  simp [hso, hsf]

/-- **`pair_sum_m` の仕様**: 組を分解するブロックの版。`pair_sum` と同じ前提で、`pair_sum_m(h)` は `pair_sum(h)` と同じ和を返し、
Hash の組を同じように消す。ヒープの末尾には、繰り返しが渡した組の配列が並ぶ。 -/
theorem pair_sum_m_call (kk ha : Nat) (es : List (Int × Int)) (d : Value) (m : Nat) (c : Ctx) (st : St)
    (hh : st.heap[ha]? = some (.hash (encP es) d m)) (hnd : (es.map Prod.fst).Nodup) (hfuel : es.length < c.fuel)
    (hfit : ∀ i, Fits c.mode (0 + (((pairsRun es es.length).2.map Prod.fst).take i).sum)) :
    table psmMs (kk + 1) "pair_sum_m" [.ref "Hash" ha] c st =
      (.ok (.int ((pairsRun es es.length).2.map Prod.fst).sum),
        { st with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) ++
            (pairsRun es es.length).2.map arrP }) := by
  have hal : ha < st.heap.length := (List.getElem?_eq_some_iff.1 hh).1
  have hall := fun K => pairs_m_loop (table psmMs kk) c st hh hnd hfuel (var "k")
    (fun k _ => .int k) (fun _ _ => rfl)
    (fun k w s hk _ => by simp [var_run, Env.lookup, hk]) K
  obtain ⟨s', hse, hsf, hso, hsh, hrun⟩ := hall (blockSumO c.mode (.int 0))
  obtain ⟨_, _, _, _, _, h1⟩ := hall (fun _ s => (.ok .nil, s))
  obtain ⟨_, _, _, _, _, h2⟩ := hall (fun _ s => (.ok (.int 0), s))
  have hsum := sumInts_ints (mode := c.mode) 0 ((pairsRun es es.length).2.map Prod.fst) hfit
  have hsum' := hsum
  simp only [ints, List.map_map, Function.comp_def] at hsum'
  have hb : denote (table psmMs kk) HashMapDelete.«pair_sum_m».body c
      { st with env := HashMapDelete.«pair_sum_m».params.zip [.ref "Hash" ha] } =
      (.ok (.int ((pairsRun es es.length).2.map Prod.fst).sum),
        { s' with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) ++
            (pairsRun es es.length).2.map arrP }) := by
    have hsend : sendBlock (table psmMs kk) (.ref "Hash" ha) "sum" [] (blockM ["%d0"] ["k", "v", "%d0"] (do
        let _ ← masgnM [(.var "k"), (.var "v")] [← var "%d0"]
        let _ ← dispatch (table psmMs kk) (← var "h") "delete" [← var "v"]
        var "k")) c { st with env := [("h", Value.ref "Hash" ha)] } =
        (.ok (.int ((pairsRun es es.length).2.map Prod.fst).sum),
          { s' with heap := st.heap.set ha (.hash (encP (pairsRun es es.length).1) d m) ++
              (pairsRun es es.length).2.map arrP }) := by
      rw [sendBlock_hash_sum_assoc, blockSendO_sum_assoc, hashSumIterO_eq (by rw [h1]) (by rw [h2]) (by rw [hrun]; simp [blockSumO, hsum']), hrun]
      simp [blockSumO, hsum', pairsHeap_done hal s' hsh]
    rw [HashMapDelete.Code.«pair_sum_m_eq»]
    simp only [HashMapDelete.Code.«pair_sum_m», RubyM.bind_run, var_run]
    exact hsend
  rw [table_call (by rfl) rfl hb]
  simp [hso]

end SpinelSem.Specs.HashMapDelete
