import SpinelSem.MarshalOps
import SpinelSem.RubyM

/-!
# Marshal のバイトの並びの補題

docs/decisions/2026-12-19-marshal.md。`Specs/MarshalDeepCopy.lean` の深い写しの仕様が使う。

- `rLong_wLong`: `w_long` で書いた数を `r_long` で読むと元の数に戻る（Fixnum の形 `i` で書く −2^30 ≤ n < 2^30 の数）
- `marshalDumpO_ints`・`marshalLoadO_ints`: Fixnum の形で書ける Integer だけの配列を `Marshal.dump` したバイト（`mIntArrBytes`）と、
  それを `Marshal.load` すると同じ要素の新しい配列になること
-/

namespace SpinelSem

/-- `w_long` で書いた −2^30 ≤ n < 2^30 の数を `r_long` で読むと n に戻り、後ろのバイトはそのまま残る。 -/
theorem rLong_wLong (n : Int) (r : List Nat) (h1 : -(2 ^ 30) ≤ n) (h2 : n < 2 ^ 30) :
    rLong (wLong n ++ r) = some (n, r) := by
  unfold wLong
  by_cases h0 : n = 0
  · subst h0; simp [rLong]
  by_cases hp : 0 < n ∧ n < 123
  · simp only [h0, hp, and_self, ite_true, ite_false, List.singleton_append]
    have hc : (n + 5).toNat < 128 := by omega
    simp only [rLong, hc, ite_true]
    have e1 : ((n + 5).toNat : Int) = n + 5 := by omega
    rw [e1]
    have : ¬ (n + 5 = 0) := by omega
    have : 4 < n + 5 := by omega
    simp [*]
  by_cases hn : -124 < n ∧ n < 0
  · simp only [h0, hp, hn, and_self, ite_true, ite_false, List.singleton_append]
    have hc : ¬ (n - 5 + 256).toNat < 128 := by omega
    simp only [rLong, hc, ite_false]
    have e1 : (((n - 5 + 256).toNat : Nat) : Int) - 256 = n - 5 := by omega
    rw [e1]
    have : ¬ (n - 5 = 0) := by omega
    have : ¬ (4 < n - 5) := by omega
    have : n - 5 < -4 := by omega
    simp [*]
  simp only [h0, hp, hn, ite_false]
  -- 多バイトの形: バイトの数で場合を分ける
  by_cases b1 : 0 ≤ n ∧ n < 256
  · have q1 : n / 256 = 0 := by omega
    simp only [wLongLoop, q1, ite_true, Option.map]
    simp [rLong, leNat]
    omega
  by_cases b2 : 0 ≤ n ∧ n < 65536
  · have q1 : n / 256 ≠ 0 := by omega
    have q1m : n / 256 ≠ -1 := by omega
    have q2 : n / 256 / 256 = 0 := by omega
    simp only [wLongLoop, q1, q1m, q2, ite_true, ite_false, Option.map]
    simp [rLong, leNat]
    omega
  by_cases b3 : 0 ≤ n ∧ n < 16777216
  · have q1 : n / 256 ≠ 0 := by omega
    have q1m : n / 256 ≠ -1 := by omega
    have q2 : n / 256 / 256 ≠ 0 := by omega
    have q2m : n / 256 / 256 ≠ -1 := by omega
    have q3 : n / 256 / 256 / 256 = 0 := by omega
    simp only [wLongLoop, q1, q1m, q2, q2m, q3, ite_true, ite_false, Option.map]
    simp [rLong, leNat]
    omega
  by_cases b4 : 0 ≤ n ∧ n < 4294967296
  · have q1 : n / 256 ≠ 0 := by omega
    have q1m : n / 256 ≠ -1 := by omega
    have q2 : n / 256 / 256 ≠ 0 := by omega
    have q2m : n / 256 / 256 ≠ -1 := by omega
    have q3 : n / 256 / 256 / 256 ≠ 0 := by omega
    have q3m : n / 256 / 256 / 256 ≠ -1 := by omega
    have q4 : n / 256 / 256 / 256 / 256 = 0 := by omega
    simp only [wLongLoop, q1, q1m, q2, q2m, q3, q3m, q4, ite_true, ite_false, Option.map]
    simp [rLong, leNat]
    omega
  by_cases c1 : -256 ≤ n ∧ n < 0
  · have r1z : n / 256 ≠ 0 := by omega
    have r1 : n / 256 = -1 := by omega
    simp only [wLongLoop, r1, ite_true, Option.map]
    simp [rLong, leNat]
    omega
  by_cases c2 : -65536 ≤ n ∧ n < 0
  · have r1 : n / 256 ≠ 0 := by omega
    have r1m : n / 256 ≠ -1 := by omega
    have r2 : n / 256 / 256 = -1 := by omega
    simp only [wLongLoop, r1, r1m, r2, ite_true, ite_false, Option.map]
    simp [rLong, leNat]
    omega
  by_cases c3 : -16777216 ≤ n ∧ n < 0
  · have r1 : n / 256 ≠ 0 := by omega
    have r1m : n / 256 ≠ -1 := by omega
    have r2 : n / 256 / 256 ≠ 0 := by omega
    have r2m : n / 256 / 256 ≠ -1 := by omega
    have r3 : n / 256 / 256 / 256 = -1 := by omega
    simp only [wLongLoop, r1, r1m, r2, r2m, r3, ite_true, ite_false, Option.map]
    simp [rLong, leNat]
    omega
  by_cases c4 : -4294967296 ≤ n ∧ n < 0
  · have r1 : n / 256 ≠ 0 := by omega
    have r1m : n / 256 ≠ -1 := by omega
    have r2 : n / 256 / 256 ≠ 0 := by omega
    have r2m : n / 256 / 256 ≠ -1 := by omega
    have r3 : n / 256 / 256 / 256 ≠ 0 := by omega
    have r3m : n / 256 / 256 / 256 ≠ -1 := by omega
    have r4 : n / 256 / 256 / 256 / 256 = -1 := by omega
    simp only [wLongLoop, r1, r1m, r2, r2m, r3, r3m, r4, ite_true, ite_false, Option.map]
    simp [rLong, leNat]
    omega
  omega

/-- Fixnum の形 `i` で書ける Integer（−2^30 ≤ x < 2^30）。 -/
def MFix (x : Int) : Prop := -(2 ^ 30) ≤ x ∧ x < 2 ^ 30

/-- Integer の列を `i` の形で並べたバイト。 -/
def mIntsBody : List Int → List Nat
  | [] => []
  | x :: xs => (105 :: wLong x) ++ mIntsBody xs

/-- Fixnum の形で書ける Integer だけの配列を `Marshal.dump` したバイト（版 4.8、`[`、長さ、要素）。 -/
def mIntArrBytes (xs : List Int) : List Nat := [4, 8, 91] ++ wLong xs.length ++ mIntsBody xs

theorem MEnc.emit_emit (e : MEnc) (a b : List Nat) : (e.emit a).emit b = e.emit (a ++ b) := by
  simp [MEnc.emit, List.append_assoc]

theorem marshalEnc_int (h : Heap) (n : Nat) (x : Int) (e : MEnc) (hx : MFix x) :
    marshalEnc h (n + 1) (.int x) e = .ok (e.emit (105 :: wLong x)) := by
  have : mFixnum x = true := by unfold mFixnum MFix at *; simp only [decide_eq_true_eq]; omega
  simp [marshalEnc, this]

theorem marshalEnc_ints (h : Heap) (n : Nat) (xs : List Int) (hx : ∀ x ∈ xs, MFix x) (e : MEnc) :
    (xs.map Value.int).foldlM (fun e x => marshalEnc h (n + 1) x e) e = .ok (e.emit (mIntsBody xs)) := by
  induction xs generalizing e with
  | nil => simp [mIntsBody, MEnc.emit]; rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldlM_cons, marshalEnc_int h n x e (hx x (by simp))]
    show List.foldlM _ (e.emit (105 :: wLong x)) _ = _
    rw [ih (fun y hy => hx y (by simp [hy])), MEnc.emit_emit]
    rfl

theorem arrGet_some {h : Heap} {a : Nat} {xs : List Value} (ha : arrGet h a = some xs) : h[a]? = some (.arr xs) := by
  unfold arrGet at ha
  split at ha <;> simp_all

/-- **`Marshal.dump` の Integer の配列**: Fixnum の形で書ける Integer だけの配列を書いたバイトは `mIntArrBytes`（決まっている）。
結果の String は新しく置いた ASCII-8BIT のバイト列の String。 -/
theorem marshalDumpO_ints (st : St) (pa : Nat) (xs : List Int) (ha : arrGet st.heap pa = some (xs.map Value.int))
    (hx : ∀ x ∈ xs, MFix x) :
    marshalDumpO (.ref "Array" pa) st =
      (.ok (.ref "String" st.heap.length), { st with heap := st.heap ++ [.byteStr .binary (mIntArrBytes xs)] }) := by
  have hg := arrGet_some ha
  unfold marshalDumpO
  rw [show st.heap.length + 2 = (st.heap.length + 1) + 1 from rfl]
  rw [marshalEnc]
  simp only [MEnc.link?, List.idxOf?, List.findIdx?_nil, hg]
  rw [marshalEnc_ints st.heap st.heap.length xs hx]
  simp [allocO, mIntArrBytes, MEnc.emit]

theorem marshalDec_int (k : Nat) (d : MDec) (x : Int) (rest : List Nat) (hx : MFix x) :
    marshalDec (k + 1) { d with rest := 105 :: (wLong x ++ rest) } = .ok (.int x, { d with rest := rest }) := by
  rw [marshalDec]
  simp [MDec.byte, MDec.long, rLong_wLong x rest hx.1 hx.2, bind, Except.bind, pure, Except.pure]

/-- 要素を1つずつ読む `f`（`marshalDec` の配列の繰り返しの本体）が、`i` の形の Integer を1つ読むなら、`mIntsBody xs` を読むと
`xs` の要素が順に足される。 -/
theorem foldlM_ints {f : List Value × MDec → Unit → Except Error (List Value × MDec)}
    (hf : ∀ (acc : List Value) (d : MDec) (x : Int) (rest : List Nat), MFix x →
      f (acc, { d with rest := 105 :: (wLong x ++ rest) }) () = .ok (acc ++ [.int x], { d with rest := rest }))
    (xs : List Int) (hx : ∀ x ∈ xs, MFix x) (acc : List Value) (d : MDec) (r : List Nat)
    (hd : d.rest = mIntsBody xs ++ r) :
    (List.replicate xs.length ()).foldlM f (acc, d) = .ok (acc ++ xs.map Value.int, { d with rest := r }) := by
  induction xs generalizing acc d with
  | nil => cases d; simp_all [mIntsBody]; rfl
  | cons x xs ih =>
    have e : d = { d with rest := 105 :: (wLong x ++ (mIntsBody xs ++ r)) } := by
      cases d; simp_all [mIntsBody]
    simp only [List.length_cons, List.replicate_succ, List.foldlM_cons]
    rw [e, hf acc d x _ (hx x (by simp))]
    simp only [bind, Except.bind]
    have := ih (fun y hy => hx y (by simp [hy])) (acc ++ [.int x]) { d with rest := mIntsBody xs ++ r } rfl
    simp only [List.append_assoc, List.singleton_append, List.map_cons] at this ⊢
    exact this

theorem mIntsBody_length (xs : List Int) : xs.length ≤ (mIntsBody xs).length := by
  induction xs with
  | nil => simp [mIntsBody]
  | cons x xs ih => simp [mIntsBody]; omega

/-- **`Marshal.load` の Integer の配列**: `mIntArrBytes xs` のバイトの String（バイト列の String か、バイトの決まらない
`Marshal.dump` の結果）を読むと、同じ要素の新しい配列（番地はいまのヒープの長さ）。 -/
theorem marshalLoadO_ints (st : St) (a : Nat) (xs : List Int)
    (hb : marshalSrc st.heap (.ref "String" a) = some (mIntArrBytes xs)) (hx : ∀ x ∈ xs, MFix x) (hl : xs.length < 2 ^ 30) :
    marshalLoadO (.ref "String" a) st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (xs.map Value.int)] }) := by
  unfold marshalLoadO
  simp only [hb, mIntArrBytes, List.cons_append, List.nil_append]
  simp only [List.length_cons]
  rw [marshalDec]
  simp [MDec.byte, MDec.long, rLong_wLong _ _ (by omega : -(2 ^ 30) ≤ (xs.length : Int)) (by omega), bind, Except.bind,
    pure, Except.pure, Nat.not_lt.mpr (mIntsBody_length xs), MDec.entry, show ¬ ((xs.length : Int) < 0) by omega]
  rw [foldlM_ints (fun acc d x rest hx => by simp only [marshalDec_int _ d x rest hx]) xs hx [] _ [] (by simp)]
  simp
  done

end SpinelSem
