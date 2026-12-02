import SpinelSem.RangeLemmas
import SpinelSem.HeapLemmas

/-!
# BalasRuby 段階17: Hash を使う仕様の証明に使う補題

docs/decisions/2026-12-01-hash.md。Hash はヒープに `HeapObj.hash 組 既定値 each の数` として置く。

- `dispatch_hash`・`sendBlock_hash`: Hash へのメソッド呼び出しは組み込みのメソッド（`hashSendO`・`blockSendO`）
- `hashLit_run`: `Hash.new(d)`（組のない Hash）はヒープの末尾に置く
- `hash_get`・`hash_set`・`hash_key`: `h[k]`・`h[k] = v`・`h.key?(k)`
- `each_hash_inv`: `h.each { |k, v| ... }` を、組ごとの不変条件で示す
- `intEntries` と `lookup_intEntries`: キーも値も Integer の組
-/

set_option linter.unusedSimpArgs false

namespace SpinelSem

section Run
variable {c : Ctx} {st : St} {mode : IntMode}

theorem dispatch_hash (call : Callee) (a : Nat) (f : String) (vs : List Value)
    [hf : EnumBuiltin "Hash" f false] :
    dispatch call (.ref "Hash" a) f vs c st = hashSendO a f vs st := by
  simp [dispatch, dispatchO, hf.ok]

/-- Hash へのブロックつきの呼び出しは、組み込みのメソッド（`each`・`each_pair`）。 -/
theorem sendBlock_hash (call : Callee) (a : Nat) (f : String) (vs : List Value) (blk : Block)
    [hf : EnumBuiltin "Hash" f true] :
    sendBlock call (.ref "Hash" a) f vs blk c st = blockSendO c.mode (fun ws s => blk.run ws c s) c.fuel (.ref "Hash" a) f vs st := by
  simp [sendBlock, blockDispatchO, hf.ok]

/-- 組のない Hash（`Hash.new(d)`）を作ると、ヒープの末尾に置く。 -/
theorem hashLit_run (d : Value) :
    hashLit [d] c st = (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ [.hash [] d 0] }) := by
  simp [hashLit, hashLitO, hashPairs, allocO]

end Run

/-- `h[k]`: キーがあればその値、なければ既定値。 -/
theorem hash_get {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} (h : hashGet st.heap a = some (es, d, n))
    {k : Value} (hk : hashKeyOk k = true) :
    hashSendO a "[]" [k] st = (.ok ((es.lookup k).getD d), st) := by
  simp [hashSendO, h, hk]

/-- `h[k] = v`: `each` の外（数が 0）なら、組を `hashInsert` で書き換える。 -/
theorem hash_set {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} (h : hashGet st.heap a = some (es, d, 0))
    {k : Value} (hk : hashKeyOk k = true) (v : Value) :
    hashSendO a "[]=" [k, v] st = (.ok v, st.setHeap a (.hash (hashInsert es k v) d 0)) := by
  simp [hashSendO, h, hk]

/-- `h.key?(k)`。 -/
theorem hash_key {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} (h : hashGet st.heap a = some (es, d, n))
    {k : Value} (hk : hashKeyOk k = true) :
    hashSendO a "key?" [k] st = (.ok (.bool (es.lookup k).isSome), st) := by
  simp [hashSendO, h, hk]

theorem hashGet_setHeap_self {st : St} {a : Nat} {o : HeapObj} (ha : a < st.heap.length) :
    (st.setHeap a o).heap[a]? = some o := by
  simp [St.setHeap, ha]

theorem hashGet_of_eq {h : Heap} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (ha : h[a]? = some (.hash es d n)) : hashGet h a = some (es, d, n) := by
  simp [hashGet, ha]

/-- 組の数を変えて戻すと、元のヒープに戻る。 -/
theorem hashIterSet_back {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (ha : st.heap[a]? = some (.hash es d n)) :
    hashIterSet (· - 1) a (hashIterSet (· + 1) a st) = st := by
  have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨env, out, heap, frames⟩ := st
  simp only at ha hlt
  have hs : (heap.set a (.hash es d (n + 1)))[a]? = some (.hash es d (n + 1)) := by simp [hlt]
  simp only [hashIterSet, St.setHeap, ha, hs, Nat.add_sub_cancel, List.set_set, St.mk.injEq, true_and, and_true]
  apply List.ext_getElem?
  intro i
  by_cases hi : i = a
  · subst hi; rw [List.getElem?_set_self hlt, ha]
  · simp [Ne.symm hi]

/-- `h.each { |k, v| ... }` の繰り返しの不変条件。各回のブロックが成功して `I (i + 1)` を保ち、ヒープの Hash の組が
変わらない（値の書き換えもしない）なら、繰り返しは `I es.length` で終わる。 -/
theorem blockLoop_hash_inv {blk : List Value → St → Outcome Value} {a : Nat} {es : List (Value × Value)} {d : Value} {m : Nat}
    (I : Nat → St → Prop) (hh : ∀ i s, I i s → hashGet s.heap a = some (es, d, m))
    (hstep : ∀ i (hi : i < es.length) s, I i s → ∃ v s', blk [es[i].1, es[i].2] s = (.ok v, s') ∧ I (i + 1) s') :
    ∀ n i s, es.length - i < n → i ≤ es.length → I i s →
      ∃ ws s', blockLoop (hashEntryBlk blk a) (timesNext es.length) i n s = (.ok ws, s') ∧ I es.length s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    have hb := hh i s hI
    by_cases hlt : i < es.length
    · obtain ⟨v, s1, h1, hI1⟩ := hstep i hlt s hI
      obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      refine ⟨v :: ws, s2, ?_, hI2⟩
      have he : hashEntry? a [.int i] s = some es[i] := by
        simp [hashEntry?, hb, List.getElem?_eq_getElem hlt]
      have hx : hashEntryBlk blk a [.int i] s = (.ok v, s1) := by
        simp only [hashEntryBlk, he]; exact h1
      simp [blockLoop, timesNext, hlt, hx, h2]
    · have hi' : i = es.length := by omega
      subst hi'
      refine ⟨[], s, ?_, hI⟩
      simp [blockLoop, timesNext]

/-- `h.each { |k, v| ... }`: 始める前に `each` の数を1つ増やした状態で不変条件 `I 0` が成り立ち、各回が組を変えずに `I` を保つなら、
`h` を返し、最後の状態の `each` の数を1つ減らしたものが結果の状態。 -/
theorem each_hash_inv {blk : List Value → St → Outcome Value} {a : Nat} {es : List (Value × Value)} {d : Value} {m : Nat}
    {bound : Nat} {st : St} (I : Nat → St → Prop) (h0 : hashGet st.heap a = some (es, d, m))
    (hh : ∀ i s, I i s → hashGet s.heap a = some (es, d, m + 1))
    (hstep : ∀ i (hi : i < es.length) s, I i s → ∃ v s', blk [es[i].1, es[i].2] s = (.ok v, s') ∧ I (i + 1) s')
    (hbound : es.length < bound) (hI0 : I 0 (hashIterSet (· + 1) a st)) :
    ∃ s', blockSendO mode blk bound (.ref "Hash" a) "each" [] st = (.ok (.ref "Hash" a), hashIterSet (· - 1) a s') ∧
      I es.length s' := by
  obtain ⟨ws, s', h, hI⟩ := blockLoop_hash_inv I hh hstep bound 0 _ (by omega) (by omega) hI0
  refine ⟨s', ?_, hI⟩
  simp [blockSendO, hashEachO, hashIterO, h0, h]

/-! ## キーも値も Integer の組 -/

/-- Integer の組のリストを、Hash の組にする。 -/
def intEntries (ps : List (Int × Int)) : List (Value × Value) := ps.map (fun p => (.int p.1, .int p.2))

theorem lookup_intEntries (ps : List (Int × Int)) (x : Int) :
    (intEntries ps).lookup (.int x) = (ps.lookup x).map .int := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y, v⟩ := p
    by_cases h : x = y
    · subst h; simp [intEntries, List.lookup]
    · have h' : (Value.int x == Value.int y) = false := by simp [h]
      have h'' : (x == y) = false := by simp [h]
      simp only [intEntries, List.map_cons, List.lookup, h', h''] at ih ⊢
      exact ih

@[simp] theorem intEntries_length (ps : List (Int × Int)) : (intEntries ps).length = ps.length := by simp [intEntries]

theorem intEntries_getElem (ps : List (Int × Int)) {i : Nat} (hi : i < (intEntries ps).length) :
    (intEntries ps)[i] = (.int (ps[i]'(by simpa using hi)).1, .int (ps[i]'(by simpa using hi)).2) := by
  simp [intEntries]

end SpinelSem
