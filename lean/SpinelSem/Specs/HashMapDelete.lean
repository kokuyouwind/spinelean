import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashMapDelete
import SpinelSem.HashIterDeleteLemmas
import SpinelSem.EnumrValsLemmas

/-!
# tests/programs/hash_map_delete.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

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
      { stdout := "[[1, 2], [3, 4]]\n[[5, 7], [6, 8]]\n[]\n[1, 3]\n[5, 6, 9]\n[110, 330, 550]\n{1 => 10, 3 => 30, 5 => 50}\n70\n{1 => 10, 2 => 20, 4 => 40}\n11\n{1 => 10, 2 => 20, 3 => 30}\n1\n{1 => 10, 2 => 20}\n[1, 3]\n{1 => 10, 3 => 30}\n2\n{1 => 10, 2 => 20}\n[3, 30]\n{1 => 10, 3 => 30, 4 => 40}\nfalse\n{1 => 10, 3 => 30}\n[10, 30]\n{1 => 10, 3 => 30}\n[3, 30]\n{1 => 10, 3 => 30}\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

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

/-- `delete` で Integer のキーの組を消す。 -/
theorem hash_delete_int (call : Callee) (c : Ctx) {s : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (hg : hashGet s.heap a = some (es, d, n)) (x : Int) :
    dispatch call (.ref "Hash" a) "delete" [.int x] c s =
      (.ok ((hashLookup es (.int x)).getD .nil), s.setHeap a (.hash (hashErase es (.int x)) d n)) := by
  rw [dispatch_hash]
  simp [hashSendO, hg, hashKeyIn, hashKeyLike, hashKeyOk, isNaNKey]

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

end SpinelSem.Specs.HashMapDelete
