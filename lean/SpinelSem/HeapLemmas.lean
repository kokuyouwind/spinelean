import SpinelSem.StringLemmas

/-!
# ヒープ・配列・ブロックを使う仕様の証明の補題

方針（docs/decisions/2026-11-30-heap-array-block.md）: 分離論理は作らず、ヒープ（`St.heap`、番地はリストの位置）を
そのまま書いた素朴な補題で進める。

- 配列のメソッドの呼び出しを、ヒープの中身の計算に書き換える（`arr_size_run` など）
- 整数の配列（`IntArrAt`）の読み書き（`arrIndex_ints`・`arrSet_ints`）
- ヒープの書き換えは、ほかの番地を変えない（`arrGet_setHeap_ne`）
- 書き換えてから値を返す本体（`let _ ← x; pure v`）を `simp` が直した `f <$> x` を、実行の形に戻す（`map_run`）
- 固定したプログラム全体の出力は、ある fuel での計算から、それより大きいすべての fuel に広げられる（`runProgram_of_fuel`）
-/

namespace SpinelSem

/-! ## 配列のメソッド -/

section Run
variable {c : Ctx} {st : St} {mode : IntMode}

theorem dispatch_array (call : Callee) (a : Nat) (f : String) (vs : List Value)
    [hf : EnumBuiltin "Array" f false] :
    dispatch call (.ref "Array" a) f vs c st = arraySendO c.mode a f vs st := by
  simp [dispatch, dispatchO, hf.ok, (hf.plain rfl rfl).1, (hf.plain rfl rfl).2, -isArrSearch]

/-- `include?`・`count`・`delete` などは、比べるものにユーザーのクラスのオブジェクトがなければ組み込みのメソッド
（docs/decisions/2026-12-24-value-object-keys.md）。 -/
theorem dispatch_array_search (call : Callee) (a : Nat) {f : String}
    (hf : f = "include?" ∨ f = "count" ∨ f = "delete" ∨ f = "rindex" ∨ f = "assoc" ∨ f = "rassoc") (vs : List Value)
    (hr : arrSearchRoute st.heap a f vs = none) (hc : enumFallback "Array" f false = false := by decide) :
    dispatch call (.ref "Array" a) f vs c st = arraySendO c.mode a f vs st := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dispatch, dispatchO, hc, isArrSearch, arrSearchO, hr]

/-- 整数の配列から整数を探すのに、要素の `==` は呼ばない。 -/
theorem arrSearchRoute_ints {h : Heap} {a : Nat} {ns : List Int} (ha : arrGet h a = some (ns.map .int)) (f : String) (n : Int) :
    arrSearchRoute h a f [.int n] = none := by
  by_cases hs : f = "<=>"
  · simp [arrSearchRoute, hs]
  have hc : ∀ p ∈ arrSearchCands h f (ns.map .int), eqMayCall p.1 = false := by
    intro p hp
    unfold arrSearchCands at hp
    split at hp <;> simp [List.mem_filterMap] at hp
    obtain ⟨m, _, rfl⟩ := hp
    rfl
  have : (arrSearchCands h f (ns.map .int)).any (fun p => eqMayCall p.1) = false := by
    simp only [List.any_eq_false, Bool.not_eq_true]; exact hc
  have hn : eqMayCall (.int n) = false := rfl
  simp only [arrSearchRoute, hs, arrGetF, ha, hn, this, Bool.or_self, Bool.false_eq_true, ite_false]

theorem arrSearchO_ints {mode : IntMode} {inv : String → List Value → St → Outcome Value} {st : St} {a : Nat} {ns : List Int}
    (ha : arrGet st.heap a = some (ns.map .int)) (f : String) (n : Int) :
    arrSearchO mode inv a f [.int n] st = arraySendO mode a f [.int n] st := by
  simp only [arrSearchO, arrSearchRoute_ints ha]

theorem dispatch_array_count (call : Callee) (a : Nat) :
    dispatch call (.ref "Array" a) "count" [] c st = arraySendO c.mode a "count" [] st :=
  dispatch_array_search call a (by simp) [] rfl

@[simp] theorem aryOrderO_ok (mode : IntMode) (inv : String → List Value → St → Outcome Value) (a : Nat) (f : String) (vs : List Value)
    (v : Value) (st1 st : St) : aryOrderO mode inv a f vs (.ok v, st1) st = (.ok v, st1) := rfl

@[simp] theorem aryOrderO_exc (mode : IntMode) (inv : String → List Value → St → Outcome Value) (a : Nat) (f : String) (vs : List Value)
    (cls m : String) (v : Value) (st1 st : St) :
    aryOrderO mode inv a f vs (.error (.exc cls m v), st1) st = (.error (.exc cls m v), st1) := rfl

/-- 配列の `min`・`max`・`sort` は、要素がどれもユーザーのクラスのオブジェクトの配列でなければ（`objCmpRoute`）組み込みのメソッド。
その結果が値だけから決まらず対象外になったときだけ、要素の `<=>` を順に呼ぶ（`aryOrderO`。docs/decisions/2026-12-26-object-order.md）。 -/
theorem dispatch_array_cmp (call : Callee) (a : Nat) {f : String} (hf : f = "min" ∨ f = "max" ∨ f = "sort") (vs : List Value)
    (hr : objCmpRoute vs (arrGet st.heap a) = false) (hv : vs = [] := by rfl) :
    dispatch call (.ref "Array" a) f vs c st =
      aryOrderO c.mode (fun g ws s => call g ws c s) a f vs (arraySendO c.mode a f vs st) st := by
  subst hv
  rcases hf with rfl | rfl | rfl <;> simp [dispatch, dispatchO, enumFallback, builtinEnumPlainNames, aryObjSendO, objRouteName, hr]

/-- 整数の配列はユーザーのクラスのオブジェクトの配列でない。 -/
theorem objCmpRoute_ints {h : Heap} {a : Nat} {ns : List Int} (vs : List Value) (ha : arrGet h a = some (ns.map .int)) :
    objCmpRoute vs (arrGet h a) = false := by
  cases ns with
  | nil => simp [ha, objCmpRoute]
  | cons n ns => simp [ha, objCmpRoute, Value.isUserObj]

/-- ヒープに置いたオブジェクト（配列でない）への呼び出しは、クラスのメソッド `C#f` をレシーバを1つ目の引数にして呼ぶ。
Hash でないこと・書き換えできる String でないことを、具体的なクラス名なら自動で示す既定の引数 `hh`・`hs` として足した。 -/
theorem dispatch_ref (call : Callee) {cls : String} (a : Nat) {f : String} (hc : (cls = "Array") = False)
    (hp : (cls = "Proc") = False) (hf : (f = "initialize") = False) (vs : List Value)
    (hh : (cls = "Hash") = False := by simp) (ha : (f = allocName) = False := by simp [allocName])
    (hs : (cls = "String") = False := by simp) :
    dispatch call (.ref cls a) f vs c st = call (methodKey cls f) (.ref cls a :: vs) c st := by
  simp [dispatch, dispatchO, hc, hp, hf, hh, ha, hs]

theorem arr_size_run {a : Nat} {ys : List Value} {hp : Heap} (hh : st.heap = hp) (h : arrGet hp a = some ys) :
    arraySendO mode a "size" [] st = (.ok (.int ys.length), st) := by
  subst hh
  simp [arraySendO, h]

/-- `ary[i]`: `long` に収まらない添字は RangeError（`arrIndexE_cases`）。 -/
theorem arr_index_run {a : Nat} {ys : List Value} {hp : Heap} (hh : st.heap = hp) (h : arrGet hp a = some ys) (i : Int) :
    arraySendO mode a "[]" [.int i] st = (arrIndexE ys i, st) := by
  subst hh
  simp [arraySendO, h]

/-- 添字が `long` に収まるときの `ary[i]`。添字がリテラルなら前提は `decide` が示す。 -/
theorem arr_index_lit_run {a : Nat} {ys : List Value} {hp : Heap} (hh : st.heap = hp) (h : arrGet hp a = some ys) {i : Int}
    (hi : inInt64 i = true := by decide) :
    arraySendO mode a "[]" [.int i] st = (.ok (arrIndex ys i), st) := by
  rw [arr_index_run hh h, arrIndexE_of_inInt64 hi]

theorem arr_set_run {a : Nat} {ys zs : List Value} {hp : Heap} (hh : st.heap = hp) (h : arrGet hp a = some ys) {i : Int} {v : Value}
    (hs : arrSet ys i v = .ok zs) :
    arraySendO mode a "[]=" [.int i, v] st = (.ok v, st.setHeap a (.arr zs)) := by
  subst hh
  simp [arraySendO, h, hs]

theorem arr_push_run {a : Nat} {ys : List Value} {hp : Heap} (hh : st.heap = hp) (h : arrGet hp a = some ys) (v : Value) :
    arraySendO mode a "push" [v] st = (.ok (.ref "Array" a), st.setHeap a (.arr (ys ++ [v]))) := by
  subst hh
  simp [arraySendO, h]

/-- 空でない配列の `pop` は、最後の要素を返して取り除く。 -/
theorem arr_pop_run_snoc {a : Nat} {ys : List Value} {v : Value} {hp : Heap} (hh : st.heap = hp) (h : arrGet hp a = some (ys ++ [v])) :
    arraySendO mode a "pop" [] st = (.ok v, st.setHeap a (.arr ys)) := by
  subst hh
  simp [arraySendO, h]

end Run

/-! ## ヒープの読み書き -/

@[simp] theorem St.setHeap_env (st : St) (a : Nat) (o : HeapObj) : (st.setHeap a o).env = st.env := rfl
@[simp] theorem St.setHeap_out (st : St) (a : Nat) (o : HeapObj) : (st.setHeap a o).out = st.out := rfl
@[simp] theorem St.setHeap_heap (st : St) (a : Nat) (o : HeapObj) : (st.setHeap a o).heap = st.heap.set a o := rfl

theorem arrGet_set_self {h : Heap} {a : Nat} (ha : a < h.length) (ys : List Value) :
    arrGet (h.set a (.arr ys)) a = some ys := by
  simp [arrGet, ha]

theorem arrGet_set_ne {h : Heap} {a b : Nat} (hab : a ≠ b) (o : HeapObj) :
    arrGet (h.set a o) b = arrGet h b := by
  simp [arrGet, hab]

theorem fieldsGet_set_self {h : Heap} {a : Nat} (ha : a < h.length) (fs : List (String × Value)) :
    fieldsGet (h.set a (.fields fs)) a = some fs := by
  simp [fieldsGet, ha]

theorem fieldsGet_set_ne {h : Heap} {a b : Nat} (hab : a ≠ b) (o : HeapObj) :
    fieldsGet (h.set a o) b = fieldsGet h b := by
  simp [fieldsGet, hab]

theorem arrGet_lt {h : Heap} {a : Nat} {ys : List Value} (hg : arrGet h a = some ys) : a < h.length := by
  unfold arrGet at hg
  rcases Nat.lt_or_ge a h.length with hl | hl
  · exact hl
  · rw [List.getElem?_eq_none hl] at hg
    cases hg

theorem fieldsGet_lt {h : Heap} {a : Nat} {fs : List (String × Value)} (hg : fieldsGet h a = some fs) :
    a < h.length := by
  unfold fieldsGet at hg
  rcases Nat.lt_or_ge a h.length with hl | hl
  · exact hl
  · rw [List.getElem?_eq_none hl] at hg
    cases hg

theorem arrGet_append {h : Heap} {a : Nat} (ha : a < h.length) (o : HeapObj) : arrGet (h ++ [o]) a = arrGet h a := by
  simp [arrGet, List.getElem?_append_left ha]

theorem fieldsGet_append {h : Heap} {a : Nat} (ha : a < h.length) (o : HeapObj) :
    fieldsGet (h ++ [o]) a = fieldsGet h a := by
  simp [fieldsGet, List.getElem?_append_left ha]

@[simp] theorem arrGet_append_self (h : Heap) (ys : List Value) : arrGet (h ++ [.arr ys]) h.length = some ys := by
  simp [arrGet]

@[simp] theorem fieldsGet_append_self (h : Heap) (fs : List (String × Value)) :
    fieldsGet (h ++ [.fields fs]) h.length = some fs := by
  simp [fieldsGet]

/-! ## ヒープに置いたオブジェクトのインスタンス変数 -/

theorem curRef_self {env : Env} {cls : String} {r : Nat} (h0 : List.lookup ctorKey env = none)
    (h : List.lookup selfKey env = some (.ref cls r)) : curRef env = some r := by
  simp [curRef, h0, h]

theorem curRef_ctor {env : Env} {cls : String} {r : Nat} (h : List.lookup ctorKey env = some (.ref cls r)) :
    curRef env = some r := by
  simp [curRef, h]

theorem ivarO_ref {st : St} {r : Nat} {fs : List (String × Value)} (hr : curRef st.env = some r)
    (hf : fieldsGet st.heap r = some fs) (x : String) : ivarO st x = (.ok (Env.lookup fs x), st) := by
  simp [ivarO, hr, hf]

theorem ivarSetO_ref {st : St} {r : Nat} {fs : List (String × Value)} (hr : curRef st.env = some r)
    (hf : fieldsGet st.heap r = some fs) (x : String) (v : Value) :
    ivarSetO st x v = (.ok v, st.setHeap r (.fields (Env.ivarUpd fs x v))) := by
  simp [ivarSetO, hr, hf]

/-- `let _ ← x; pure v` で終わる本体（インスタンス変数を書き換えてから `true` を返すなど）は、`simp` が
`(fun _ => v) <$> x` に直す（`bind_pure_comp`）。それを、`x` を実行してから値を返す形に戻す。 -/
theorem map_run {α β : Type} (f : α → β) (x : RubyM α) (c : Ctx) (st : St) :
    (f <$> x) c st = bindO (x c st) (fun a s => (.ok (f a), s)) := by
  rw [← bind_pure_comp]; rfl

theorem fieldsGet_arrGet_ne {h : Heap} {r b : Nat} {fs : List (String × Value)} {ys : List Value}
    (hf : fieldsGet h r = some fs) (ha : arrGet h b = some ys) : b ≠ r := by
  rintro rfl
  unfold fieldsGet at hf
  unfold arrGet at ha
  split at hf <;> split at ha <;> simp_all

/-! ## ブロック -/

theorem Env.lookup_filter_ne (env : Env) {x y : String} (h : y ≠ x) :
    Env.lookup (env.filter (·.1 != x)) y = env.lookup y := by
  have := Env.lookup_set_of_ne env Value.nil h
  rwa [Env.set, Env.lookup_cons, ite_eq_right h] at this

/-- 配列 `ys`（番地 `b`）の要素についての繰り返しの不変条件。各回のブロックが成功して `I (i + 1)` を保ち、
ヒープの配列が変わらないなら、繰り返しは `I ys.length` で終わる（残りの回数が上限より少ないこと）。 -/
theorem blockLoop_arr_inv {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value}
    (I : Nat → St → Prop) (hh : ∀ i s, I i s → arrGet s.heap b = some ys)
    (hstep : ∀ i (hi : i < ys.length) s, I i s → ∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s') :
    ∀ n i s, ys.length - i < n → i ≤ ys.length → I i s →
      ∃ ws s', blockLoop blk (arrNext b) i n s = (.ok ws, s') ∧ I ys.length s' := by
  intro n
  induction n with
  | zero => intro i s h; omega
  | succ n ih =>
    intro i s hn hi hI
    have hb := hh i s hI
    by_cases hlt : i < ys.length
    · obtain ⟨v, s1, h1, hI1⟩ := hstep i hlt s hI
      obtain ⟨ws, s2, h2, hI2⟩ := ih (i + 1) s1 (by omega) (by omega) hI1
      refine ⟨v :: ws, s2, ?_, hI2⟩
      simp [blockLoop, arrNext, hb, List.getElem?_eq_getElem hlt, h1, h2]
    · have hi' : i = ys.length := by omega
      subst hi'
      refine ⟨[], s, ?_, hI⟩
      simp [blockLoop, arrNext, hb]

/-- `ary.each { ... }`: 上の不変条件で、配列を返す。 -/
theorem each_arr_inv {blk : List Value → St → Outcome Value} {b : Nat} {ys : List Value} {bound : Nat} {st : St}
    (I : Nat → St → Prop) (hh : ∀ i s, I i s → arrGet s.heap b = some ys)
    (hstep : ∀ i (hi : i < ys.length) s, I i s → ∃ v s', blk [ys[i]] s = (.ok v, s') ∧ I (i + 1) s')
    (hbound : ys.length < bound) (h0 : I 0 st) :
    ∃ s', blockSendO mode blk bound (.ref "Array" b) "each" [] st = (.ok (.ref "Array" b), s') ∧ I ys.length s' := by
  obtain ⟨ws, s', h, hI⟩ := blockLoop_arr_inv I hh hstep bound 0 st (by omega) (by omega) h0
  exact ⟨s', by simp [blockSendO, h], hI⟩

/-! ## 整数の配列 -/

/-- 整数のリストを、配列の要素の値のリストにする。 -/
def ints (xs : List Int) : List Value := xs.map .int

@[simp] theorem ints_length (xs : List Int) : (ints xs).length = xs.length := by simp [ints]

theorem arrIndex_ints (xs : List Int) {i : Nat} (hi : i < xs.length) :
    arrIndex (ints xs) i = .int (xs.getD i 0) := by
  have hn : normIndex xs.length (i : Int) = i := by simp [normIndex]; omega
  have hi' : (0 : Int) ≤ i ∧ (i : Int) < xs.length := ⟨by omega, by omega⟩
  simp only [arrIndex, ints, List.length_map, hn, hi', and_self, ite_true, Int.toNat_natCast]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

theorem arrIndexE_ints (xs : List Int) {i : Nat} (hi : i < xs.length) :
    arrIndexE (ints xs) i = .ok (.int (xs.getD i 0)) := by
  rw [arrIndexE_of_lt (by simpa [ints] using hi), arrIndex_ints xs hi]

theorem arrSet_ints (xs : List Int) {i : Nat} (hi : i < xs.length) (v : Int) :
    arrSet (ints xs) i (.int v) = .ok (ints (xs.set i v)) := by
  have hn : normIndex xs.length (i : Int) = i := by simp [normIndex]; omega
  have h0 : ¬ ((i : Int) < 0) := by omega
  have hi' : (i : Int) < xs.length := by omega
  simp only [arrSet, ints, List.length_map, hn, h0, hi', ite_true, ite_false, Int.toNat_natCast]
  simp [List.map_set]

/-! ## プログラム全体 -/

/-- 固定したプログラムの実行結果は、ある fuel で fuel 切れでない結果が出れば、それ以上のすべての fuel で同じ。
（`runProgram` を具体的な fuel で計算した結果を、`∃ N, ∀ fuel ≥ N` の形にする） -/
theorem runProgram_of_fuel {m : IntMode} {p : Program} {F : Nat} {r : RunResult} (h : runProgram m F p = r)
    (hr : r.error ≠ some .outOfFuel) : ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel p = r := by
  refine ⟨F, fun fuel hf => ?_⟩
  rw [runProgram_eq] at h ⊢
  have hc := conv_of_adjust (h ▸ hr)
  rw [runTop_mono hf p [] _ hc, h]

/-- 整数のリストが整列済み（小さい順。等しいものを許す）。`Specs/BinarySearch.lean` と `Specs/InsertionSort.lean` で使う。 -/
def Sorted (xs : List Int) : Prop := ∀ i j, i ≤ j → j < xs.length → xs.getD i 0 ≤ xs.getD j 0

end SpinelSem
