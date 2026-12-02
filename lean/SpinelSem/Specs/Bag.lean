import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Bag
import SpinelSem.YieldLemmas

/-!
# tests/programs/bag.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Bag.Code.<メソッド名>`）と、
それが評価器と一致すること（`Bag.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Bag.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Bag

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/bag.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Bag.program =
      { stdout := "52\n14\n60\n3\n5\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階5: yield とブロックを渡すメソッドを使う Ruby のプログラムの定理

`tests/programs/bag.rb`（整数を入れる袋のクラス。`each` と `inject` を `yield` で自作し、`sum` をその上に作る）を
Ruby のまま書き、仕様をここで証明する。流れは段階1〜4と同じで、翻訳した Lean のコード（`FromRuby/Bag.lean` の `Code`）について示す。

- `bag_each`: 自作の `each` の高階の仕様（ブロックについての不変条件から、繰り返し全体の結果を出す）
- `bag_inject`: 自作の `inject` の高階の仕様（ブロックが関数 `g` のようにふるまうなら `foldl g`）。`bag_each` を使って示す
- `bag_sum`: `inject(0) { |s, x| s + x }` は要素の和。`bag_inject` を使って示す
- `bag_each_no_block`: ブロックなしの `each` は LocalJumpError
- `program_output`: bag.rb 全体の出力（両モード）

docs/decisions/2026-11-30-yield.md
-/

/-- bag.rb のメソッド表（クラス `Bag` のメソッド。`@items` は initialize の中でしか代入しないので、値オブジェクトのクラス）。 -/
def bagMs : Methods := Bag.«Bag».toMethods

-- ブロックを渡す呼び出しの名前は、メソッド表にはなく、`each` を指す（`rfl` で計算できる）
example : blockTarget? bagMs (blockName (methodKey "Bag" "each")) = some (methodKey "Bag" "each") := by rfl
example : bagMs.find? (blockName (methodKey "Bag" "each")) = none := by rfl

/-- 袋の表し方: 値オブジェクト `Bag` の `@items` が番地 `b` の配列。 -/
def bagObj (b : Nat) : Value := .obj "Bag" [("@items", .ref "Array" b)]

/-- **自作の `each`**（高階の仕様）: ブロック `y` が、`i` 回目の要素 `ys[i]` で呼ばれるたびに不変条件 `J i` を `J (i + 1)` に進め、
ローカル変数とヒープを変えないなら、`each` は自分自身を返し、`J ys.length` で終わる（要素を順に1回ずつブロックに渡す）。
`J` はローカル変数によらない性質（出力・`frames` に積んだ呼び出し元の変数など）。繰り返しの上限は長さより大きいこと。 -/
theorem bag_each (b k : Nat) (ys : List Value) (c : Ctx) (y : Blk) (st : St)
    (ha : arrGet st.heap b = some ys) (hfuel : ys.length < c.fuel)
    (hm : c.mode = .cruby ∨ ys.length < 9223372036854775807)
    (J : Nat → St → Prop) (hJ : ∀ i s (e : Env), J i s → J i { s with env := e }) (h0 : J 0 st)
    (hy : ∀ i (hi : i < ys.length) s, J i s → s.heap = st.heap →
      ∃ v s', y [ys[i]] s = (.ok v, s') ∧ s'.env = s.env ∧ s'.heap = s.heap ∧ J (i + 1) s') :
    ∃ s', table bagMs (k + 1) (blockName (methodKey "Bag" "each")) [bagObj b] { c with blk := some y } st =
      (.ok (bagObj b), s') ∧ s'.env = st.env ∧ s'.heap = st.heap ∧ J ys.length s' := by
  let E : Nat → Env := fun i => [("i", .int i), (blockMarker, .bool true), (selfKey, bagObj b)]
  obtain ⟨c', hc'⟩ : ∃ c' : Ctx, c' = { c with blk := some y } := ⟨_, rfl⟩
  rw [← hc']
  have hmode : c'.mode = c.mode := by rw [hc']
  have hcf : c'.fuel = c.fuel := by rw [hc']
  have hcb : c'.blk = some y := by rw [hc']
  rw [← hmode] at hm
  rw [← hcf] at hfuel
  clear hc'
  have hc0 : Fits c'.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c'.mode 1 := fits_of_le (by decide) (by decide)
  have hfit : ∀ i, i < ys.length → Fits c'.mode ((i : Int) + 1) := fun i hi =>
    fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
  have hcur : ∀ i, curFields (E i) = some [("@items", .ref "Array" b)] := fun i => by
    simp [E, curFields, List.lookup, ctorKey, blockMarker, selfKey, bagObj]
  have hbody : ∃ s2, denote (table bagMs k) Bag.Bag.«each».body c'
      { st with env := (blockMarker, .bool true) :: [selfKey].zip [bagObj b] } = (.ok (bagObj b), s2) ∧
      s2.heap = st.heap ∧ J ys.length s2 := by
    rw [Bag.Code.Bag.«each_eq»]
    simp only [Bag.Code.Bag.«each», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
    generalize hW : whileM _ _ _ _ = W
    let P : St → Prop := fun s => ∃ i, i ≤ ys.length ∧ s.env = E i ∧ s.heap = st.heap ∧ J i s
    let Q : St → Prop := fun s => ∃ i, s.env = E i ∧ s.heap = st.heap ∧ J ys.length s
    let μ : St → Nat := fun s => match s.env.lookup "i" with
      | .int n => (ys.length - n).toNat
      | _ => 0
    have he0 : Env.set ((blockMarker, Value.bool true) :: [selfKey].zip [bagObj b]) "i" (.int 0) = E 0 := by
      simp [E, Env.set, blockMarker, selfKey]
    have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
    case p0 => exact ⟨0, by omega, he0, rfl, hJ 0 st _ h0⟩
    case μ0 => simp [μ, Env.set, Env.lookup_cons, blockMarker, selfKey]; omega
    case step =>
      clear hW
      rintro s ⟨i, hi, hse, hsh, hJi⟩
      have hcs : curFields s.env = some [("@items", .ref "Array" b)] := by rw [hse]; exact hcur i
      refine ⟨.bool (decide ((i : Int) < ys.length)), s, ?_, ?_, ?_⟩
      · simp [rubym, hse, E, Env.lookup_cons, ivar_run_of (st := s) "@items" hcs, dispatch_array,
          arr_size_run (st := s) hsh ha, evalBinOp_lt]
      · intro hc
        simp only [truthy_bool, decide_eq_true_eq] at hc
        have hlt : i < ys.length := by exact_mod_cast hc
        obtain ⟨v, s', hys, hse', hsh', hJ'⟩ := hy i hlt s hJi hsh
        refine ⟨.int ((i : Int) + 1), { s' with env := E (i + 1) }, ?_, ⟨i + 1, hlt, rfl, by simp [hsh', hsh], hJ _ _ _ hJ'⟩, ?_⟩
        · have hm' : List.lookup blockMarker s.env = some (.bool true) := by simp [hse, E, List.lookup, blockMarker]
          simp only [RubyM.bind_run, ivar_run_of (st := s) "@items" hcs, bindO_ok, var_run, dispatch_array,
            arr_index_run (st := s) hsh ha, arrIndex_of_lt ys hlt, yieldM_run hcb hm', hys]
          simp only [Env.lookup_cons, ite_true, hse, E, dispatch_array, Env.lookup_cons]
          simp only [show ("i" = "i") = True from eq_self _, ite_true, dispatch_array, RubyM.bind_run,
            arr_index_run (st := s) hsh ha, arrIndex_of_lt ys hlt, bindO_ok, yieldM_run hcb hm', hys, lit_run hc1,
            var_run, hse', hse]
          have hl : (E i).lookup "i" = .int i := by simp [E, Env.lookup_cons]
          simp only [hl, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_add (hfit i hlt), liftE_ok, bindO_ok, assign_run, hse', hse]
          simp [E, Env.set, blockMarker, selfKey]
        · simp [μ, hse, E, Env.lookup_cons]; omega
      · intro hc
        simp only [truthy_bool, decide_eq_false_iff_not] at hc
        have hi' : i = ys.length := by omega
        exact ⟨i, hse, hsh, hi' ▸ hJi⟩
    obtain ⟨s', rfl, i, hse, hsh, hJs⟩ := hres
    refine ⟨s', ?_, hsh, hJs⟩
    simp [bindO_ok, selfVal, evalSelf, hse, E, List.lookup, liftE, selfKey, blockMarker]
  obtain ⟨s2, hb, hh, hJ2⟩ := hbody
  exact ⟨{ s2 with env := st.env },
    table_block_call (m := { name := methodKey "Bag" "each", params := [selfKey], body := Bag.Bag.«each».body })
      rfl rfl rfl rfl hb, rfl, hh, hJ _ _ _ hJ2⟩

/-- 畳み込みの途中の値: 先頭の `i` 個を `g` で畳み込んだもの。 -/
def foldPre (g : Int → Int → Int) (a : Int) (xs : List Int) (i : Nat) : Int := (xs.take i).foldl g a

theorem foldPre_succ (g : Int → Int → Int) (a : Int) (xs : List Int) {i : Nat} (hi : i < xs.length) :
    foldPre g a xs (i + 1) = g (foldPre g a xs i) xs[i] := by
  unfold foldPre
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

theorem foldPre_length (g : Int → Int → Int) (a : Int) (xs : List Int) : foldPre g a xs xs.length = xs.foldl g a := by
  unfold foldPre; rw [List.take_of_length_le (Nat.le_refl _)]

theorem foldPre_zero (g : Int → Int → Int) (a : Int) (xs : List Int) : foldPre g a xs 0 = a := rfl

/-- **自作の `inject`**（高階の仕様）: ブロック `y` が2つの整数の関数 `g` のようにふるまう（途中の値 `acc` と要素 `x` で呼ぶと、
状態を変えずに `g acc x` を返す）なら、`inject(a)` は `xs.foldl g a` を返し、状態を変えない。
`y` についての仮定は、呼び出し元の変数を積んだ `frames` とヒープが呼び出し前のままの状態についてだけ。 -/
theorem bag_inject (b k : Nat) (xs : List Int) (a : Int) (c : Ctx) (y : Blk) (st : St) (g : Int → Int → Int)
    (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807)
    (hy : ∀ i (hi : i < xs.length) (s : St), s.frames = st.frames → s.heap = st.heap →
      y [.int (foldPre g a xs i), .int xs[i]] s = (.ok (.int (foldPre g a xs (i + 1))), s)) :
    table bagMs (k + 2) (blockName (methodKey "Bag" "inject")) [bagObj b, .int a] { c with blk := some y } st =
      (.ok (.int (xs.foldl g a)), st) := by
  obtain ⟨c', hc'⟩ : ∃ c' : Ctx, c' = { c with blk := some y } := ⟨_, rfl⟩
  rw [← hc']
  have hmode : c'.mode = c.mode := by rw [hc']
  have hcf : c'.fuel = c.fuel := by rw [hc']
  have hcb : c'.blk = some y := by rw [hc']
  rw [← hmode] at hm
  rw [← hcf] at hfuel
  clear hc'
  let E0 : Env := [(blockMarker, .bool true), (selfKey, bagObj b), ("acc", .int a)]
  let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
    List.lookup "acc" E = some (.int (foldPre g a xs i)) ∧ List.lookup blockMarker E = some (.bool true) ∧
    List.lookup "x" E = none
  let Y : Blk := yieldBlkO ["x"] ["x"] ((blockM ["x"] ["x"] (do assign "acc" (← yieldM [← var "acc", ← var "x"]))).body c')
  have hE := bag_each b k (ints xs) c' Y { st with env := E0, frames := E0 :: st.frames } ha (by simpa using hfuel)
    (by simpa using hm) J (fun i s e h => h)
    ⟨rfl, rfl, E0, rfl, by simp [E0, List.lookup, blockMarker, selfKey, foldPre_zero], by simp [E0, List.lookup, blockMarker],
      by simp [E0, List.lookup, blockMarker, selfKey]⟩ ?step
  case step =>
    intro i hi s ⟨hsh, hso, E, hsf, hacc, hmk, hx⟩ _
    simp only [ints_length] at hi
    have hxi : (ints xs)[i]'(by simpa using hi) = .int xs[i] := by simp [ints]
    rw [hxi]
    simp only [Y]
    rw [yieldBlkO_cons hsf]
    have hm1 : List.lookup blockMarker (E.set "x" (.int xs[i])) = some (.bool true) := by
      rw [lookup_set_ne _ _ (by decide)]; exact hmk
    simp only [blockM, yieldArgs, bindParams, List.headD, List.tail, RubyM.bind_run, var_run, bindO_ok,
      Env.lookup_set_self, Env.lookup_set_of_ne _ _ (show "acc" ≠ "x" by decide), Env.lookup_of_lookup hacc]
    rw [yieldM_run hcb (st := { env := E.set "x" (Value.int xs[i]), out := s.out, heap := s.heap, frames := st.frames }) hm1,
      hy i hi { env := E.set "x" (Value.int xs[i]), out := s.out, heap := s.heap, frames := st.frames } rfl hsh]
    simp only [bindO_ok, assign_run]
    refine ⟨_, _, rfl, rfl, rfl, hsh, hso, _, rfl, ?_, ?_, ?_⟩
    · simp only [restoreVars, hx]
      rw [lookup_filter_ne _ (by decide), lookup_set_self]
    · simp only [restoreVars, hx]
      rw [lookup_filter_ne _ (by decide), lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hmk]
    · simp only [restoreVars, hx]
      exact lookup_filter_self _ _
  obtain ⟨s', hs', -, -, hsh, hso, E, hsf, hacc, -, -⟩ := hE
  have hb : denote (table bagMs (k + 1)) Bag.Bag.«inject».body c'
      { st with env := (blockMarker, .bool true) :: [selfKey, "acc"].zip [bagObj b, .int a] } =
      (.ok (.int (xs.foldl g a)), { s' with env := E, frames := st.frames }) := by
    rw [Bag.Code.Bag.«inject_eq»]
    have hself : selfVal c' { st with env := (blockMarker, .bool true) :: [selfKey, "acc"].zip [bagObj b, .int a] } =
        (.ok (bagObj b), { st with env := E0 }) := by
      simp [selfVal, evalSelf, liftE, List.lookup, blockMarker, selfKey, E0]
    simp only [Bag.Code.Bag.«inject», RubyM.bind_run, hself, bindO_ok]
    rw [bagObj, sendBlock_obj _ _ _ (by decide), ← bagObj]
    rw [callBlockO_ok hs' hsf]
    simp only [bindO_ok, var_run, Env.lookup_of_lookup hacc, ints_length, foldPre_length]
  refine (table_block_call (m := { name := methodKey "Bag" "inject", params := [selfKey, "acc"], body := Bag.Bag.«inject».body })
      rfl rfl rfl rfl hb).trans ?_
  cases st; cases s'; simp_all

theorem foldl_add_eq (xs : List Int) : ∀ a : Int, xs.foldl (· + ·) a = a + xs.sum := by
  induction xs with
  | nil => intro a; simp
  | cons x xs ih => intro a; simp [ih, Int.add_assoc]

theorem foldPre_add (xs : List Int) (i : Nat) : foldPre (· + ·) 0 xs i = (xs.take i).sum := by
  simp [foldPre, foldl_add_eq]

/-- **`sum`**（`inject(0) { |s, x| s + x }`）は、袋の要素の和を返し、状態を変えない。
途中の和が Integer の範囲に収まり、繰り返しの上限が長さより大きいこと。 -/
theorem bag_sum (b k : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel)
    (hm : c.mode = .cruby ∨ xs.length < 9223372036854775807) (hfit : ∀ i, Fits c.mode (xs.take i).sum) :
    table bagMs (k + 3) (methodKey "Bag" "sum") [bagObj b] c st = (.ok (.int xs.sum), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let E0 : Env := [(selfKey, bagObj b)]
  let Ys : Blk := yieldBlkO ["s", "x"] ["s", "x"]
    ((blockM ["s", "x"] ["s", "x"] (do binop .add (← var "s") (← var "x"))).body c)
  have hI := bag_inject b k xs 0 c Ys { st with env := E0, frames := E0 :: st.frames } (· + ·) ha hfuel hm ?hy
  case hy =>
    intro i hi s hsf hsh
    simp only [Ys]
    rw [yieldBlkO_cons hsf]
    have hadd : Fits c.mode (foldPre (· + ·) 0 xs i + xs[i]) := by
      have := hfit (i + 1)
      rwa [← foldPre_add, foldPre_succ _ _ _ hi] at this
    simp only [blockM, yieldArgs, bindParams, List.headD, List.tail, RubyM.bind_run, var_run, bindO_ok,
      Env.lookup_set_self, Env.lookup_set_of_ne _ _ (show "s" ≠ "x" by decide), binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_add hadd, liftE_ok,
      foldPre_succ _ _ _ hi]
    obtain ⟨se, so, sh, sf⟩ := s
    simp only at hsf
    subst hsf
    simp [restoreVars, E0, Env.set, List.lookup, selfKey]
  have hs : selfVal c { st with env := [selfKey].zip [bagObj b] } = (.ok (bagObj b), { st with env := E0 }) := by
    simp [selfVal, evalSelf, liftE, List.lookup, selfKey, E0]
  refine table_call_pure (m := { name := methodKey "Bag" "sum", params := [selfKey], body := Bag.Bag.«sum».body })
    { st with env := E0 } rfl rfl ?_ rfl
  rw [Bag.Code.Bag.«sum_eq»]
  simp only [Bag.Code.Bag.«sum», RubyM.bind_run, hs, bindO_ok, lit_run hc0]
  rw [bagObj, sendBlock_obj _ _ _ (by decide), ← bagObj]
  rw [callBlockO_ok hI rfl]
  simp [foldl_add_eq]

/-- ブロックなしで `each` を呼ぶと、空でない袋では `yield` が LocalJumpError（CRuby も Spinel も同じ）。 -/
theorem bag_each_no_block (b k : Nat) (y : Value) (ys : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some (y :: ys)) (hfuel : 0 < c.fuel) :
    ∃ s', table bagMs (k + 1) (methodKey "Bag" "each") [bagObj b] c st = (.error noBlockError, s') := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  obtain ⟨n, hn⟩ : ∃ n, c.fuel = n + 1 := ⟨c.fuel - 1, by omega⟩
  let E : Env := [("i", .int 0), (selfKey, bagObj b)]
  have hcur : curFields E = some [("@items", .ref "Array" b)] := by
    simp [E, curFields, List.lookup, ctorKey, selfKey, bagObj]
  have hb : denote (table bagMs k) Bag.Bag.«each».body c { st with env := [selfKey].zip [bagObj b] } =
      (.error noBlockError, { st with env := E }) := by
    rw [Bag.Code.Bag.«each_eq»]
    have he : Env.set ([selfKey].zip [bagObj b]) "i" (.int 0) = E := by simp [E, Env.set, selfKey]
    simp only [Bag.Code.Bag.«each», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, he, whileM, hn, whileLoop_succ]
    have hit : Env.lookup [("@items", Value.ref "Array" b)] "@items" = .ref "Array" b := rfl
    have hi0 : Env.lookup E "i" = .int 0 := rfl
    simp only [RubyM.bind_run, var_run, ivar_run_of (st := { st with env := E }) "@items" hcur, bindO_ok, dispatch_array, hit, hi0,
      liftE_ok, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_lt,
      arr_size_run (st := { st with env := E }) rfl ha, arr_index_run (st := { st with env := E }) rfl ha]
    simp [rubym, Env.lookup_cons, evalBinOp_lt, yieldM, yieldO, List.lookup, blockMarker, E, selfKey, noBlockError]
  exact ⟨_, table_call_error (m := { name := methodKey "Bag" "each", params := [selfKey], body := Bag.Bag.«each».body })
    rfl rfl hb⟩

end SpinelSem.Specs.Bag
