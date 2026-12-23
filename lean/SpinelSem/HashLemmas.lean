import SpinelSem.HeapLemmas
import SpinelSem.LogicLemmas

/-!
# Hash を使う仕様の証明に使う補題

docs/decisions/2026-12-01-hash.md。Hash はヒープに `HeapObj.hash 組 既定値 each の数` として置く。

- `dispatch_hash`・`sendBlock_hash`: Hash へのメソッド呼び出しは組み込みのメソッド（`hashSendO`・`blockSendO`）
- `hash_delete_int`: `h.delete(x)`（Integer のキー）
- `hashLit_run`: `Hash.new(d)`（組のない Hash）はヒープの末尾に置く
- `hash_get`・`hash_set`・`hash_key`: `h[k]`・`h[k] = v`・`h.key?(k)`
- `each_hash_inv`: `h.each { |k, v| ... }` を、組ごとの不変条件で示す
- `intEntries` と `lookup_intEntries`: キーも値も Integer の組
- docs/decisions/2026-12-05-float-hash-keys.md: キーは `eql?` で比べる（`keyNorm` で -0.0 を 0.0 にそろえる `hashLookup`）。
  `KeyAgrees es k`（`es` のどのキーも、`keyNorm` でそろえて `k` と同じなのは `k` そのものだけ）なら、`hashLookup`・`hashInsert`・
  `hashErase` は値の等しさで比べた形（`List.lookup`）と同じ。Float でないキー（`keyAgrees_rigid`）と、どのキーも `hashKeyOk` の
  表（`keyAgrees_ok`）はいつもそう
-/

namespace SpinelSem

section Run
variable {c : Ctx} {st : St} {mode : IntMode}

/-- 引数の並び `vs` の先頭（Hash のメソッドのキー）が、`hash`・`eql?` を定義したクラスのオブジェクトでないこと
（docs/decisions/2026-12-24-value-object-keys.md）。引数の形から自動で見つかる。 -/
class PlainKeyArg (vs : List Value) : Prop where
  ok : ∀ h, ownKeyArg h vs = false

instance : PlainKeyArg [] := ⟨fun _ => rfl⟩
instance {n : Int} {vs : List Value} : PlainKeyArg (.int n :: vs) := ⟨fun _ => rfl⟩
instance {s : String} {vs : List Value} : PlainKeyArg (.str s :: vs) := ⟨fun _ => rfl⟩
instance {s : String} {vs : List Value} : PlainKeyArg (.sym s :: vs) := ⟨fun _ => rfl⟩
instance {f : Float.Model} {vs : List Value} : PlainKeyArg (.float f :: vs) := ⟨fun _ => rfl⟩
instance {b : Bool} {vs : List Value} : PlainKeyArg (.bool b :: vs) := ⟨fun _ => rfl⟩
instance {vs : List Value} : PlainKeyArg (.nil :: vs) := ⟨fun _ => rfl⟩
instance {c : String} {fs : List (String × Value)} {vs : List Value} : PlainKeyArg (.obj c fs :: vs) := ⟨fun _ => rfl⟩
instance {a : Nat} {vs : List Value} : PlainKeyArg (.ref "Array" a :: vs) := ⟨fun _ => rfl⟩
instance {a : Nat} {vs : List Value} : PlainKeyArg (.ref "Hash" a :: vs) := ⟨fun _ => rfl⟩
instance {a : Nat} {vs : List Value} : PlainKeyArg (.ref "Set" a :: vs) := ⟨fun _ => rfl⟩
instance {a : Nat} {vs : List Value} : PlainKeyArg (.ref "String" a :: vs) := ⟨fun _ => rfl⟩

/-- キーにできる値（`hashKeyOk`。数・文字列・Symbol など）では、`hash` を呼ばない。 -/
theorem PlainKeyArg.of_ok {k : Value} (hk : hashKeyOk k = true) (vs : List Value) : PlainKeyArg (k :: vs) :=
  ⟨fun _ => by cases k <;> simp_all [hashKeyOk]⟩

theorem dispatch_hash (call : Callee) (a : Nat) (f : String) (vs : List Value)
    [hf : EnumBuiltin "Hash" f false] [hk : PlainKeyArg vs] :
    dispatch call (.ref "Hash" a) f vs c st = hashSendO a f vs st := by
  simp [dispatch, dispatchO, hf.ok, hk.ok, -ownKeyArg]

/-- Hash へのブロックつきの呼び出しは、組み込みのメソッド（`each`・`each_pair`）。 -/
theorem sendBlock_hash (call : Callee) (a : Nat) (f : String) (vs : List Value) (blk : Block)
    [hf : EnumBuiltin "Hash" f true] [hp : PairKeep blk f] :
    sendBlock call (.ref "Hash" a) f vs blk c st = blockSendO c.mode (fun ws s => blk.run ws c s) c.fuel (.ref "Hash" a) f vs st := by
  simp [sendBlock, blockDispatchO, hp.ok, hf.ok]

/-- `h.delete(x)` で Integer のキー `x` の組を消す。消した組の値（なければ nil）を返す。 -/
theorem hash_delete_int (call : Callee) (c : Ctx) {s : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (hg : hashGet s.heap a = some (es, d, n)) (x : Int) :
    dispatch call (.ref "Hash" a) "delete" [.int x] c s =
      (.ok ((hashLookup es (.int x)).getD .nil), s.setHeap a (.hash (hashErase es (.int x)) d n)) := by
  rw [dispatch_hash]
  simp [hashSendO, hg, hashKeyIn, hashKeyLike, hashKeyOk, isNaNKey]

/-- 組のない Hash（`Hash.new(d)`）を作ると、ヒープの末尾に置く。 -/
theorem hashLit_run (d : Value) :
    hashLit [d] c st = (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ [.hash [] d 0] }) := by
  simp [hashLit, hashLitO, hashLitKeysOk, hashPairs, allocO]

end Run

/-! ## キーの比べ方 -/

/-- `hashKeyOk` のキー（NaN でも -0.0 でもない）は `keyNorm` で変わらない。 -/
theorem keyNorm_of_ok {v : Value} (hv : hashKeyOk v = true) : keyNorm v = v := by
  cases v with
  | float f =>
    have : isNegZeroF f = false := by
      simp only [hashKeyOk, floatKeyOk] at hv
      unfold isNegZeroF
      generalize f.unpack = u at hv ⊢
      rcases u with _ | _ | ⟨_ | _⟩ | _ <;> simp_all
    simp [keyNorm, this]
  | _ => rfl

/-- `hashKeyOk` のキーは NaN ではない。 -/
theorem isNaNKey_of_ok {v : Value} (hv : hashKeyOk v = true) : isNaNKey v = false := by
  cases v with
  | float f =>
    simp only [hashKeyOk, floatKeyOk] at hv
    simp only [isNaNKey]
    generalize f.unpack = u at hv ⊢
    cases u <;> simp_all
  | _ => rfl

theorem hashKeyLike_of_ok {v : Value} (hv : hashKeyOk v = true) : hashKeyLike v = true := by
  cases v <;> simp_all [hashKeyLike]

/-- `hashKeyOk` のキーは、どの表でも探したり足したりしてよい。 -/
theorem hashKeyIn_of_ok (es : List (Value × Value)) {k : Value} (hk : hashKeyOk k = true) : hashKeyIn es k = true := by
  simp [hashKeyIn, hashKeyLike_of_ok hk, isNaNKey_of_ok hk]

/-- `es` のどのキーも、`keyNorm` でそろえて `k` と同じなのは `k` そのものだけ（-0.0 と 0.0 が両方に出ない）。 -/
def KeyAgrees (es : List (Value × Value)) (k : Value) : Prop := ∀ p ∈ es, keyNorm p.1 = keyNorm k → p.1 = k

/-- Float でないキーは、どの表とも `KeyAgrees`（`keyNorm` は Float でない値を変えず、Float を Float に写す）。 -/
theorem keyAgrees_rigid (es : List (Value × Value)) {k : Value} (hk : ∀ f, k ≠ .float f) : KeyAgrees es k := by
  intro p _ h
  cases k with
  | float f => exact absurd rfl (hk f)
  | _ =>
    obtain ⟨v, w⟩ := p
    cases v <;> simp_all [keyNorm] <;> split at h <;> simp_all

/-- キーがどれも `hashKeyOk` の表と `hashKeyOk` のキーは `KeyAgrees`。 -/
theorem keyAgrees_ok {es : List (Value × Value)} {k : Value} (hes : ∀ p ∈ es, hashKeyOk p.1 = true) (hk : hashKeyOk k = true) :
    KeyAgrees es k := by
  intro p hp h
  rwa [keyNorm_of_ok (hes p hp), keyNorm_of_ok hk] at h

theorem KeyAgrees.cons {p : Value × Value} {es : List (Value × Value)} {k : Value} (h : KeyAgrees (p :: es) k) :
    KeyAgrees es k := fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Float でないキー（Integer・String・Symbol・nil・true・false）は、どの表でも探したり足したりしてよく、値の等しさで探す。 -/
@[simp] theorem hashKeyIn_int (es : List (Value × Value)) (n : Int) : hashKeyIn es (.int n) = true := rfl
@[simp] theorem hashKeyIn_str (es : List (Value × Value)) (t : String) : hashKeyIn es (.str t) = true := rfl
@[simp] theorem hashKeyIn_sym (es : List (Value × Value)) (t : String) : hashKeyIn es (.sym t) = true := rfl
@[simp] theorem hashKeyIn_nil (es : List (Value × Value)) : hashKeyIn es .nil = true := rfl
@[simp] theorem hashKeyIn_bool (es : List (Value × Value)) (b : Bool) : hashKeyIn es (.bool b) = true := rfl

/-- `KeyAgrees` なら、`eql?` で探すのは値の等しさで探すのと同じ。 -/
theorem hashLookup_of_agrees {es : List (Value × Value)} {k : Value} (h : KeyAgrees es k) : hashLookup es k = es.lookup k := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    obtain ⟨v, w⟩ := p
    have ih' := ih h.cons
    simp only [hashLookup, List.map_cons, List.lookup] at ih' ⊢
    by_cases hv : v = k
    · subst hv; simp
    · have h1 : (keyNorm k == keyNorm v) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun e => hv (h _ List.mem_cons_self e.symm)
      have h2 : (k == v) = false := by simp [Ne.symm hv]
      rw [h1, h2]; exact ih'

@[simp] theorem hashLookup_int (es : List (Value × Value)) (n : Int) : hashLookup es (.int n) = es.lookup (.int n) :=
  hashLookup_of_agrees (keyAgrees_rigid es (by simp))
@[simp] theorem hashLookup_str (es : List (Value × Value)) (t : String) : hashLookup es (.str t) = es.lookup (.str t) :=
  hashLookup_of_agrees (keyAgrees_rigid es (by simp))
@[simp] theorem hashLookup_sym (es : List (Value × Value)) (t : String) : hashLookup es (.sym t) = es.lookup (.sym t) :=
  hashLookup_of_agrees (keyAgrees_rigid es (by simp))
@[simp] theorem hashLookup_nil (es : List (Value × Value)) : hashLookup es .nil = es.lookup .nil :=
  hashLookup_of_agrees (keyAgrees_rigid es (by simp))
@[simp] theorem hashLookup_bool (es : List (Value × Value)) (b : Bool) : hashLookup es (.bool b) = es.lookup (.bool b) :=
  hashLookup_of_agrees (keyAgrees_rigid es (by simp))

theorem hashInsert_of_agrees {es : List (Value × Value)} {k : Value} (h : KeyAgrees es k) (v : Value) :
    hashInsert es k v = if (es.lookup k).isSome then es.map (fun p => if p.1 = k then (k, v) else p) else es ++ [(k, v)] := by
  rw [hashInsert, hashLookup_of_agrees h]
  congr 1
  apply List.map_congr_left
  intro p hp
  by_cases hk : p.1 = k
  · simp [hk]
  · have : keyNorm p.1 ≠ keyNorm k := fun e => hk (h p hp e)
    simp [hk, this]

theorem hashErase_of_agrees {es : List (Value × Value)} {k : Value} (h : KeyAgrees es k) :
    hashErase es k = es.filter (fun p => p.1 ≠ k) := by
  apply List.filter_congr
  intro p hp
  by_cases hk : p.1 = k
  · simp [hk]
  · have : keyNorm p.1 ≠ keyNorm k := fun e => hk (h p hp e)
    simp [hk, this]

/-- 値 `w` を並べた組の表をキー `x` で探す: `keyNorm` でそろえて同じキーがあれば `w`。 -/
theorem hashLookup_map_pair (U : List Value) (w x : Value) :
    hashLookup (U.map (fun y => (y, w))) x = if keyNorm x ∈ U.map keyNorm then some w else none := by
  have : (U.map (fun y => (y, w))).map (fun p => (keyNorm p.1, p.2)) = (U.map keyNorm).map (fun y => (y, w)) := by
    simp [List.map_map, Function.comp_def]
  rw [hashLookup, this]
  induction (U.map keyNorm) with
  | nil => simp
  | cons y U ih =>
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : keyNorm x = y
    · subst h; simp
    · have : (keyNorm x == y) = false := by simp [h]
      simp [this, ih, h]

/-- `h[k]`: `eql?` で等しいキーがあればその値、なければ既定値（`hashLookup`。主張の変更は
docs/trust-boundary/statement-history.md）。 -/
theorem hash_get {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} (h : hashGet st.heap a = some (es, d, n))
    {k : Value} (hk : hashKeyIn es k = true) :
    hashSendO a "[]" [k] st = (.ok ((hashLookup es k).getD d), st) := by
  simp [hashSendO, h, hk]

/-- `h[k] = v`: `each` の外（数が 0）なら、組を `hashInsert` で書き換える。 -/
theorem hash_set {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} (h : hashGet st.heap a = some (es, d, 0))
    {k : Value} (hk : hashKeyOk k = true) (v : Value) :
    hashSendO a "[]=" [k, v] st = (.ok v, st.setHeap a (.hash (hashInsert es k v) d 0)) := by
  simp [hashSendO, h, hashKeyIn_of_ok es hk]

/-- `h.key?(k)`（`hashLookup`）。 -/
theorem hash_key {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} (h : hashGet st.heap a = some (es, d, n))
    {k : Value} (hk : hashKeyIn es k = true) :
    hashSendO a "key?" [k] st = (.ok (.bool (hashLookup es k).isSome), st) := by
  simp [hashSendO, h, hk]

/-- `h[k]`（`KeyAgrees` のとき）: 値の等しさで探した値。`hashKeyOk` のキーで、表に -0.0 のキーがなければこれ。 -/
theorem hash_get_agrees {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} (h : hashGet st.heap a = some (es, d, n))
    {k : Value} (hk : hashKeyOk k = true) (hag : KeyAgrees es k) :
    hashSendO a "[]" [k] st = (.ok ((es.lookup k).getD d), st) := by
  rw [hash_get h (hashKeyIn_of_ok es hk), hashLookup_of_agrees hag]

/-- `h.key?(k)`（`KeyAgrees` のとき）。 -/
theorem hash_key_agrees {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} (h : hashGet st.heap a = some (es, d, n))
    {k : Value} (hk : hashKeyOk k = true) (hag : KeyAgrees es k) :
    hashSendO a "key?" [k] st = (.ok (.bool (es.lookup k).isSome), st) := by
  rw [hash_key h (hashKeyIn_of_ok es hk), hashLookup_of_agrees hag]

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

/-- 繰り返しの間に組が消えていなければ（組が始めたときと同じなら）、`hashSkipW` は `i` 回目をそのまま渡す。 -/
theorem hashSkipArg_same {es : List (Value × Value)} {a : Nat} {d : Value} {m : Nat} {ws : List Value} {s : St}
    (h : hashGet s.heap a = some (es, d, m)) : hashSkipArg es a ws s = some ws := by
  unfold hashSkipArg
  split <;> simp_all

theorem hashSkipW_same {es : List (Value × Value)} {a : Nat} {d : Value} {m : Nat}
    {W : List Value → St → Outcome Value} {ws : List Value} {s : St}
    (h : hashGet s.heap a = some (es, d, m)) : hashSkipW es a W ws s = W ws s := by
  simp [hashSkipW, hashSkipArg_same h]

/-- `h.each { |k, v| ... }` の繰り返しの不変条件。各回のブロックが成功して `I (i + 1)` を保ち、ヒープの Hash の組が
変わらない（値の書き換えもしない）なら、繰り返しは `I es.length` で終わる。 -/
theorem blockLoop_hash_inv {blk : List Value → St → Outcome Value} {a : Nat} {es : List (Value × Value)} {d : Value} {m : Nat}
    (I : Nat → St → Prop) (hh : ∀ i s, I i s → hashGet s.heap a = some (es, d, m))
    (hstep : ∀ i (hi : i < es.length) s, I i s → ∃ v s', blk [es[i].1, es[i].2] s = (.ok v, s') ∧ I (i + 1) s') :
    ∀ n i s, es.length - i < n → i ≤ es.length → I i s →
      ∃ ws s', blockLoop (hashSkipW es a (hashEntryBlk blk a)) (timesNext es.length) i n s = (.ok ws, s') ∧
        I es.length s' := by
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
      have hx : hashSkipW es a (hashEntryBlk blk a) [.int i] s = (.ok v, s1) := by
        rw [hashSkipW_same hb]; simp only [hashEntryBlk, he]; exact h1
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
