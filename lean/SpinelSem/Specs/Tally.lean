import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Tally
import SpinelSem.HashLemmas

/-!
# tests/programs/tally.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Tally.Code.<メソッド名>`）と、
それが評価器と一致すること（`Tally.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Tally.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Tally

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/tally.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Tally.program =
      { stdout := "3\n3\n2\n0\n6\n1\n-1\n3\n", error := some (.exc "KeyError" "key not found: 4") } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem SpinelSem.FromRuby

/-!
### BalasRuby 段階17: Hash を使う Ruby のプログラムの定理

`tests/programs/tally.rb`（要素ごとに出てきた回数を数える `tally`、値の合計 `total`、キーがあればその値の `count_of`）を
Ruby のまま書き、仕様をここで証明する（docs/decisions/2026-12-01-hash.md）。

- `tally_call`: `tally(xs)`（整数の配列）は、新しい Hash をヒープの末尾に置いて返す。組は `tallyList xs`
  （出てきた順のキーと回数）、既定値は 0
- `total_call`: キーも値も Integer の Hash について、`total(h)` は値の合計を返し、状態を変えない
- `total_tally`: `total(tally(xs))` は `xs` の長さ（回数の合計は要素の数）
- `count_of_call`: `count_of(h, k, d)` はキーがあればその値、なければ `d`
- `program_output`: ファイル全体の出力（両モード）。最後の `t.fetch(4)` は KeyError
-/

/-! ## 回数の表の仕様（Lean の関数） -/

/-- 表 `ps`（キーと回数）に `x` を1つ数える: あれば回数を1増やし（位置は変えない）、なければ末尾に回数 1 で足す。 -/
def bump (ps : List (Int × Int)) (x : Int) : List (Int × Int) :=
  match ps.lookup x with
  | some n => ps.map (fun p => if p.1 = x then (x, n + 1) else p)
  | none => ps ++ [(x, 1)]

/-- `xs` の要素ごとの回数の表（キーは最初に出てきた順）。 -/
def tallyList (xs : List Int) : List (Int × Int) := xs.foldl bump []

/-- 表の `x` の回数（なければ 0）。 -/
def cnt (ps : List (Int × Int)) (x : Int) : Int := (ps.lookup x).getD 0

/-- 値の合計。 -/
def valSum (ps : List (Int × Int)) : Int := (ps.map (·.2)).sum

/-- 表の性質: キーが重ならず、回数は 0 以上。 -/
def Good (ps : List (Int × Int)) : Prop := (ps.map (·.1)).Nodup ∧ ∀ p ∈ ps, 0 ≤ p.2

theorem tallyList_take_succ (xs : List Int) {i : Nat} (hi : i < xs.length) :
    tallyList (xs.take (i + 1)) = bump (tallyList (xs.take i)) xs[i] := by
  simp only [tallyList]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

theorem lookup_mem {ps : List (Int × Int)} {x n : Int} (h : ps.lookup x = some n) : (x, n) ∈ ps := by
  induction ps with
  | nil => simp [List.lookup] at h
  | cons p ps ih =>
    obtain ⟨y, v⟩ := p
    by_cases hxy : x = y
    · subst hxy; simp [List.lookup] at h; simp [h]
    · have : (x == y) = false := by simp [hxy]
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_none_not_mem {ps : List (Int × Int)} {x : Int} (h : ps.lookup x = none) : x ∉ ps.map (·.1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨y, v⟩ := p
    by_cases hxy : x = y
    · subst hxy; simp [List.lookup] at h
    · have : (x == y) = false := by simp [hxy]
      simp only [List.lookup, this] at h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hxy, ih h⟩

/-- キーが重ならないとき、`x` の回数を `n + 1` にすると合計が1増える（`n` はいまの回数）。 -/
theorem valSum_update {ps : List (Int × Int)} {x n : Int} (hnd : (ps.map (·.1)).Nodup) (h : ps.lookup x = some n) :
    valSum (ps.map (fun p => if p.1 = x then (x, n + 1) else p)) = valSum ps + 1 := by
  induction ps with
  | nil => simp [List.lookup] at h
  | cons p ps ih =>
    obtain ⟨y, v⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hxy : y = x
    · subst hxy
      simp [List.lookup] at h
      subst h
      have hrest : ps.map (fun p => if p.1 = y then (y, v + 1) else p) = ps := by
        rw [List.map_congr_left (g := id) (fun p hp => by
          have : p.1 ≠ y := fun he => hnd.1 (he ▸ List.mem_map_of_mem hp)
          simp [this]), List.map_id]
      simp [valSum, hrest]
      omega
    · have : (x == y) = false := by simp [Ne.symm hxy]
      simp only [List.lookup, this] at h
      have ih' := ih hnd.2 h
      simp only [valSum, List.map_cons, List.sum_cons, hxy, ite_false] at ih' ⊢
      omega

theorem keys_update (ps : List (Int × Int)) (x n : Int) :
    (ps.map (fun p => if p.1 = x then (x, n + 1) else p)).map (·.1) = ps.map (·.1) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  by_cases hp : p.1 = x <;> simp [hp]

/-- `bump` は表の性質を保ち、合計を1増やす。 -/
theorem bump_good {ps : List (Int × Int)} (hg : Good ps) (x : Int) :
    Good (bump ps x) ∧ valSum (bump ps x) = valSum ps + 1 := by
  obtain ⟨hnd, hpos⟩ := hg
  unfold bump
  cases h : ps.lookup x with
  | some n =>
    have hn : 0 ≤ n := hpos _ (lookup_mem h)
    refine ⟨⟨by rw [keys_update ps x n]; exact hnd, ?_⟩, valSum_update hnd h⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    by_cases hqx : q.1 = x
    · simp [hqx]; omega
    · simp [hqx]; exact hpos q hq
  | none =>
    refine ⟨⟨?_, ?_⟩, by simp [valSum]⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      intro he; subst he
      exact lookup_none_not_mem h ha
    · intro p hp
      simp at hp
      rcases hp with hp | hp
      · exact hpos p hp
      · subst hp; show (0 : Int) ≤ 1; decide

theorem tallyList_good (xs : List Int) : Good (tallyList xs) ∧ valSum (tallyList xs) = xs.length := by
  suffices ∀ (ys : List Int) (ps : List (Int × Int)), Good ps → Good (ys.foldl bump ps) ∧ valSum (ys.foldl bump ps) = valSum ps + ys.length by
    have := this xs [] ⟨List.nodup_nil, by simp⟩
    simpa [tallyList, valSum] using this
  intro ys
  induction ys with
  | nil => intro ps hg; simp [hg]
  | cons y ys ih =>
    intro ps hg
    obtain ⟨hg1, hs1⟩ := bump_good hg y
    obtain ⟨hg2, hs2⟩ := ih (bump ps y) hg1
    refine ⟨hg2, ?_⟩
    simp only [List.foldl_cons, hs2, hs1, List.length_cons]
    omega

theorem valSum_nonneg : ∀ {ps : List (Int × Int)}, (∀ p ∈ ps, 0 ≤ p.2) → 0 ≤ valSum ps
  | [], _ => by simp [valSum]
  | p :: ps, h => by
    have h1 := h p (by simp)
    have h2 := valSum_nonneg (ps := ps) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [valSum, List.map_cons, List.sum_cons] at h2 ⊢
    omega

theorem le_valSum : ∀ {ps : List (Int × Int)}, (∀ p ∈ ps, 0 ≤ p.2) → ∀ q ∈ ps, q.2 ≤ valSum ps
  | [], _, _, hq => by simp at hq
  | p :: ps, h, q, hq => by
    have hrest : ∀ r ∈ ps, 0 ≤ r.2 := fun r hr => h r (List.mem_cons_of_mem _ hr)
    have h2 := valSum_nonneg hrest
    have h1 := h p (by simp)
    simp only [valSum, List.map_cons, List.sum_cons] at h2 ⊢
    rcases List.mem_cons.1 hq with rfl | hq
    · omega
    · have := le_valSum hrest q hq
      simp only [valSum] at this
      omega

/-- 回数は 0 以上で、合計より大きくない。 -/
theorem cnt_le {ps : List (Int × Int)} (hg : Good ps) (x : Int) : 0 ≤ cnt ps x ∧ cnt ps x ≤ valSum ps := by
  unfold cnt
  cases h : ps.lookup x with
  | none => exact ⟨by simp, by simpa using valSum_nonneg hg.2⟩
  | some n =>
    have hmem := lookup_mem h
    exact ⟨hg.2 _ hmem, le_valSum hg.2 _ hmem⟩

/-- Hash の `h[x] = h[x] + 1` は、表の `bump`。 -/
theorem hashInsert_bump (ps : List (Int × Int)) (x : Int) :
    hashInsert (intEntries ps) (.int x) (.int (cnt ps x + 1)) = intEntries (bump ps x) := by
  unfold hashInsert bump cnt
  rw [lookup_intEntries]
  cases h : ps.lookup x with
  | some n =>
    simp only [Option.map_some, Option.isSome_some, ite_true, Option.getD_some, intEntries, List.map_map]
    apply List.map_congr_left
    intro p _
    by_cases hp : p.1 = x <;> simp [hp]
  | none => simp [intEntries]

theorem lookup_intEntries_getD (ps : List (Int × Int)) (x : Int) :
    ((intEntries ps).lookup (.int x)).getD (.int 0) = .int (cnt ps x) := by
  rw [lookup_intEntries]; unfold cnt; cases ps.lookup x <;> rfl

/-! ## ヒープの末尾の Hash -/

theorem arrGet_append {H : Heap} {b : Nat} (hb : b < H.length) (o : HeapObj) : arrGet (H ++ [o]) b = arrGet H b := by
  simp [arrGet, List.getElem?_append_left hb]

theorem hashGet_last (H : Heap) (es : List (Value × Value)) (d : Value) (n : Nat) :
    hashGet (H ++ [.hash es d n]) H.length = some (es, d, n) := by
  simp [hashGet]

theorem set_last (H : Heap) (o o' : HeapObj) : (H ++ [o]).set H.length o' = H ++ [o'] := by
  simp [List.set_append_right]

theorem arrGet_lt {H : Heap} {b : Nat} {ys : List Value} (h : arrGet H b = some ys) : b < H.length := by
  unfold arrGet at h
  cases hb : H[b]? with
  | none => simp [hb] at h
  | some o => exact (List.getElem?_eq_some_iff.1 hb).1

/-! ## tally(xs) -/

/-- **`tally(xs)` の仕様**: 番地 `b` の整数の配列 `xs` について、呼び出しは新しい Hash をヒープの末尾に置いて返す。
組は `tallyList xs`（最初に出てきた順のキーと回数）、既定値は 0。出力とほかのヒープは変えない。
Spinel モードでは要素の数が int64 に収まり、繰り返しの上限が長さより大きいこと。 -/
theorem tally_call (ms : Methods) (hms : ms.find? "tally" = some Tally.«tally») (b k : Nat) (xs : List Int)
    (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs))
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) (hfuel : xs.length < c.fuel) :
    table ms (k + 1) "tally" [.ref "Array" b] c st =
      (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ [.hash (intEntries (tallyList xs)) (.int 0) 0] }) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hbl := arrGet_lt ha
  let H := st.heap.length
  let S : Nat → St := fun i =>
    { env := [("counts", .ref "Hash" H), ("xs", .ref "Array" b)], out := st.out,
      heap := st.heap ++ [.hash (intEntries (tallyList (xs.take i))) (.int 0) 0], frames := st.frames }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM ["x"] ["x"] (do
      dispatch (table ms k) (← var "counts") "[]=" [← var "x",
        ← binop .add (← dispatch (table ms k) (← var "counts") "[]" [← var "x"]) (← lit 1)])).run ws c s
  have hstep : ∀ i (hi : i < (ints xs).length) (s : St), s = S i → ∃ v s',
      blk [(ints xs)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
    intro i hi s hs
    subst hs
    simp only [ints_length] at hi
    have hg := (tallyList_good (xs.take i)).1
    have hsum := (tallyList_good (xs.take i)).2
    have hle := cnt_le hg xs[i]
    have hfit : Fits c.mode (cnt (tallyList (xs.take i)) xs[i] + 1) := by
      apply fits_of_or
      rcases hm with h | h
      · exact .inl h
      · right
        have : (List.take i xs).length = i := by simp; omega
        rw [hsum, this] at hle
        omega
    refine ⟨.int (cnt (tallyList (xs.take i)) xs[i] + 1), S (i + 1), ?_, rfl⟩
    have hgS : hashGet (S i).heap H = some (intEntries (tallyList (xs.take i)), .int 0, 0) := hashGet_last _ _ _ _
    simp only [blk, blockM, Block.run, blockO]
    simp [List.lookup, S, ints, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, dispatch_hash,
      hashSendO, hashGet_last, hashKeyOk, lookup_intEntries_getD, evalBinOp_add hfit, lit_run hc1, hashInsert_bump,
      St.setHeap, set_last, H, tallyList_take_succ xs hi]
  have hE : sendBlock (table ms k) (.ref "Array" b) "each" []
      (blockM ["x"] ["x"] (do
        dispatch (table ms k) (← var "counts") "[]=" [← var "x",
          ← binop .add (← dispatch (table ms k) (← var "counts") "[]" [← var "x"]) (← lit 1)])) c (S 0) =
      (.ok (.ref "Array" b), S xs.length) := by
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ints xs) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; simp only [S]; rw [arrGet_append hbl]; exact ha) hstep (by simpa using hfuel) rfl
    simp only [ints_length] at hs'
    rw [sendBlock_array, ← hs']; exact h
  have hbody : denote (table ms k) Tally.«tally».body c { st with env := Tally.«tally».params.zip [.ref "Array" b] } =
      (.ok (.ref "Hash" H), S xs.length) := by
    rw [Tally.Code.«tally_eq»]
    have hp : Tally.«tally».params = ["xs"] := rfl
    simp only [Tally.Code.«tally», hp, RubyM.bind_run, bindO_ok, lit_run hc0, hashLit_run, assign_run]
    have hs0 : ({ env := Env.set (["xs"].zip [Value.ref "Array" b]) "counts" (.ref "Hash" st.heap.length),
                  out := st.out, heap := st.heap ++ [.hash [] (.int 0) 0], frames := st.frames } : St) = S 0 := by
      simp [S, Env.set, tallyList, intEntries, H]
    have hv : var "xs" c (S 0) = (.ok (.ref "Array" b), S 0) := by simp [var_run, S, Env.lookup_cons]
    rw [hs0, hv, bindO_ok, hE, bindO_ok]
    simp [var_run, S, Env.lookup_cons]
  rw [table_call hms rfl hbody]
  simp [S, H, List.take_length]

/-! ## total(h) -/

theorem hashGet_iterSet {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} (f : Nat → Nat)
    (ha : st.heap[a]? = some (.hash es d n)) : hashGet (hashIterSet f a st).heap a = some (es, d, f n) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 ha
  simp [hashIterSet, heq, St.setHeap, hashGet, hlt]

theorem valSum_take_succ (ps : List (Int × Int)) {i : Nat} (hi : i < ps.length) :
    valSum (ps.take (i + 1)) = valSum (ps.take i) + ps[i].2 := by
  simp only [valSum]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append]
  simp

/-- **`total(h)` の仕様**: 番地 `a` の Hash の組がキーも値も Integer（`intEntries ps`）なら、呼び出しは値の合計を返し、
状態を変えない（`each` の数も元に戻る）。途中の和が Integer の範囲に収まり（Spinel モード）、繰り返しの上限が組の数より大きいこと。 -/
theorem total_call (ms : Methods) (hms : ms.find? "total" = some Tally.«total») (a k : Nat) (ps : List (Int × Int))
    (d : Value) (m : Nat) (c : Ctx) (st : St) (ha : st.heap[a]? = some (.hash (intEntries ps) d m))
    (hm : ∀ i, Fits c.mode (valSum (ps.take i))) (hfuel : ps.length < c.fuel) :
    table ms (k + 1) "total" [.ref "Hash" a] c st = (.ok (.int (valSum ps)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let T : Nat → St := fun i => { st with env := [("sum", .int (valSum (ps.take i))), ("h", .ref "Hash" a)] }
  let S : Nat → St := fun i => hashIterSet (· + 1) a (T i)
  have hTa : ∀ i, (T i).heap[a]? = some (.hash (intEntries ps) d m) := fun _ => ha
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM ["k", "v"] ["k", "v"] (do assign "sum" (← binop .add (← var "sum") (← var "v")))).run ws c s
  have hstep : ∀ i (hi : i < (intEntries ps).length) (s : St), s = S i → ∃ v s',
      blk [(intEntries ps)[i].1, (intEntries ps)[i].2] s = (.ok v, s') ∧ s' = S (i + 1) := by
    intro i hi s hs
    subst hs
    simp only [intEntries_length] at hi
    have hadd : Fits c.mode (valSum (ps.take i) + ps[i].2) := by have := hm (i + 1); rwa [valSum_take_succ ps hi] at this
    refine ⟨.int (valSum (ps.take i) + ps[i].2), S (i + 1), ?_, rfl⟩
    simp only [blk, blockM, Block.run, blockO, intEntries_getElem]
    simp [List.lookup, S, T, hashIterSet, ha, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
      evalBinOp_add hadd, valSum_take_succ ps hi, St.setHeap]
  have hE : sendBlock (table ms k) (.ref "Hash" a) "each" []
      (blockM ["k", "v"] ["k", "v"] (do assign "sum" (← binop .add (← var "sum") (← var "v")))) c (T 0) =
      (.ok (.ref "Hash" a), T ps.length) := by
    obtain ⟨s', h, hs'⟩ := each_hash_inv (blk := blk) (es := intEntries ps) (bound := c.fuel) (st := T 0)
      (fun i s => s = S i) (hashGet_of_eq ha) (fun i s hs => by subst hs; exact hashGet_iterSet _ (hTa i))
      hstep (by simpa using hfuel) rfl
    simp only [intEntries_length] at hs'
    rw [sendBlock_hash, h, hs']
    simp only [S]
    rw [hashIterSet_back (hTa _)]
  refine table_call_pure (m := Tally.«total») (T ps.length) hms rfl ?_ rfl rfl
  rw [Tally.Code.«total_eq»]
  have hp : Tally.«total».params = ["h"] := rfl
  simp only [Tally.Code.«total», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  have hs0 : ({ st with env := Env.set (["h"].zip [Value.ref "Hash" a]) "sum" (.int 0) } : St) = T 0 := by
    simp [T, Env.set, valSum]
  have hv : var "h" c (T 0) = (.ok (.ref "Hash" a), T 0) := by simp [var_run, T, Env.lookup_cons]
  rw [hs0, hv, bindO_ok, hE, bindO_ok]
  simp [var_run, T, Env.lookup_cons, List.take_length]

/-! ## total(tally(xs)) -/

theorem valSum_take_le {ps : List (Int × Int)} (hp : ∀ p ∈ ps, 0 ≤ p.2) (i : Nat) :
    0 ≤ valSum (ps.take i) ∧ valSum (ps.take i) ≤ valSum ps := by
  have h1 := valSum_nonneg (ps := ps.take i) (fun p hq => hp p (List.mem_of_mem_take hq))
  have h2 := valSum_nonneg (ps := ps.drop i) (fun p hq => hp p (List.mem_of_mem_drop hq))
  have he : valSum ps = valSum (ps.take i) + valSum (ps.drop i) := by
    have h := congrArg valSum (List.take_append_drop i ps)
    simp only [valSum, List.map_append, List.sum_append] at h ⊢
    omega
  omega

theorem bump_length_le (ps : List (Int × Int)) (x : Int) : (bump ps x).length ≤ ps.length + 1 := by
  unfold bump; cases ps.lookup x <;> simp

theorem tallyList_length_le (xs : List Int) : (tallyList xs).length ≤ xs.length := by
  suffices ∀ (ys : List Int) (ps : List (Int × Int)), (ys.foldl bump ps).length ≤ ps.length + ys.length by
    simpa [tallyList] using this xs []
  intro ys
  induction ys with
  | nil => intro ps; simp
  | cons y ys ih =>
    intro ps
    have h1 := bump_length_le ps y
    have h2 := ih (bump ps y)
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- **`total(tally(xs))` は `xs` の長さ**: `tally` が作った Hash（ヒープの末尾）の値を `total` で足すと、要素の数になる。
状態も `tally` の後のまま。条件は `tally_call` と同じ。 -/
theorem total_tally (ms : Methods) (hmt : ms.find? "tally" = some Tally.«tally») (hms : ms.find? "total" = some Tally.«total»)
    (b k : Nat) (xs : List Int) (c : Ctx) (st : St) (ha : arrGet st.heap b = some (ints xs))
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) (hfuel : xs.length < c.fuel) :
    ∃ v st1, table ms (k + 1) "tally" [.ref "Array" b] c st = (.ok v, st1) ∧
      table ms (k + 1) "total" [v] c st1 = (.ok (.int xs.length), st1) := by
  refine ⟨_, _, tally_call ms hmt b k xs c st ha hm hfuel, ?_⟩
  obtain ⟨hg, hsum⟩ := tallyList_good xs
  have hfit : ∀ i, Fits c.mode (valSum ((tallyList xs).take i)) := by
    intro i
    have := valSum_take_le hg.2 i
    apply fits_of_or
    rcases hm with h | h
    · exact .inl h
    · right; omega
  have hlen := tallyList_length_le xs
  have h := total_call ms hms st.heap.length k (tallyList xs) (.int 0) 0 c
    { st with heap := st.heap ++ [.hash (intEntries (tallyList xs)) (.int 0) 0] } (by simp) hfit (by omega)
  rw [h, hsum]

/-! ## count_of(h, k, d) -/

/-- **`count_of(h, x, d)` の仕様**: 番地 `a` の Hash の組がキーも値も Integer なら、`x` があればその値、なければ `d` を返し、
状態を変えない（`h[x]` の既定値は使わない）。 -/
theorem count_of_call (ms : Methods) (hms : ms.find? "count_of" = some Tally.«count_of») (a k : Nat)
    (ps : List (Int × Int)) (d0 : Value) (m : Nat) (x : Int) (dv : Value) (c : Ctx) (st : St)
    (ha : st.heap[a]? = some (.hash (intEntries ps) d0 m)) :
    table ms (k + 1) "count_of" [.ref "Hash" a, .int x, dv] c st =
      (.ok (match ps.lookup x with | some n => .int n | none => dv), st) := by
  have hg := hashGet_of_eq ha
  refine table_call_pure (m := Tally.«count_of») { st with env := [("h", .ref "Hash" a), ("k", .int x), ("d", dv)] }
    hms rfl ?_ rfl rfl
  rw [Tally.Code.«count_of_eq»]
  have hp : Tally.«count_of».params = ["h", "k", "d"] := rfl
  simp only [Tally.Code.«count_of», hp]
  cases hl : ps.lookup x with
  | some n =>
    simp [rubym, var_run, Env.lookup_cons, List.zip, dispatch_hash, hashSendO, hg, hashKeyOk, lookup_intEntries, hl]
  | none =>
    simp [rubym, var_run, Env.lookup_cons, List.zip, dispatch_hash, hashSendO, hg, hashKeyOk, lookup_intEntries, hl]

end SpinelSem.Specs.Tally
