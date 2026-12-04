import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SearchBreak
import SpinelSem.BlockCtlLemmas

/-!
# tests/programs/search_break.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SearchBreak.Code.<メソッド名>`）と、
それが評価器と一致すること（`SearchBreak.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SearchBreak.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SearchBreak

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/search_break.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SearchBreak.program =
      { stdout := "3\n\n10\n30\n25\n200\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem.FromRuby

/-!
### BalasRuby 段階7: block_given?・next・break を使う Ruby のプログラムの定理

`tests/programs/search_break.rb`（0 から n - 1 までをブロックに渡すトップレベルのメソッド `each_below` と、その上の
探索・和）を Ruby のまま書き、仕様をここで証明する。流れは段階1〜6と同じで、翻訳した Lean のコード
（`FromRuby/SearchBreak.lean` の `Code`）について示す。

- `each_below_run`: `each_below` の高階の仕様。ブロックが `j` 回目まで成功し、`j` 回目で止まる（`break` など）なら、
  そこで止まる（`j = n` なら最後まで回って `n` を返す）
- `index_of_found` / `index_of_missing`: **`break` で早期終了する探索**。`t` が最初に現れる位置を返し、なければ nil
- `sum_below_block` / `sum_below_plain`: **`block_given?` で分岐するメソッド**。ブロックがあればブロックの値の和、
  なければ 0 + 1 + ... + (n - 1)
- `odd_sum_spec`: `next` で偶数を飛ばした和
- `program_output`: search_break.rb 全体の出力（両モード）

docs/decisions/2026-11-30-block-control.md
-/

/-- search_break.rb のメソッド表（トップレベルの `def` は、後に書いたものが先頭）。 -/
def sbMs : Methods := [SearchBreak.«odd_sum», SearchBreak.«sum_below», SearchBreak.«index_of», SearchBreak.«each_below»]

-- ブロックを渡す呼び出しの名前は、メソッド表にはなく、`each_below` を指す（`rfl` で計算できる）
example : blockTarget? sbMs (blockName "each_below") = some "each_below" := by rfl
example : sbMs.find? (blockName "each_below") = none := by rfl

/-- `each_below` の中のローカル変数（`i` 回目）。 -/
def ebEnv (n i : Nat) : Env := [("i", .int i), (blockMarker, .bool true), ("n", .int n)]

/-- **`each_below`**（高階の仕様）: ブロック `y` が、`i < j` 回目（引数 `i`）では成功して不変条件 `J i` を `J (i + 1)` に進め、
ローカル変数を変えず、`j < n` なら `j` 回目で `next`・`break`・`return`（段階12で足した前提）以外の失敗（`yield` で呼ばれたブロックの `break` は `brkOut`）で
止まって `R` が成り立つとする。このとき `j = n` なら `each_below(n)` は `n` を返して `J n` で終わり、`j < n` ならブロックと
同じ失敗で止まる。`J` はローカル変数によらない性質。繰り返しの上限は `n` より大きく、`n` は Integer の範囲に収まること。 -/
theorem each_below_run (k n j : Nat) (c : Ctx) (y : Blk) (st : St) (hj : j ≤ n)
    (hfuel : n < c.fuel) (hm : Fits c.mode n)
    (J : Nat → St → Prop) (hJ : ∀ i s (e : Env), J i s → J i { s with env := e }) (h0 : J 0 st)
    (hstep : ∀ i, i < j → ∀ s, J i s → ∃ v s', y [.int i] s = (.ok v, s') ∧ s'.env = s.env ∧ J (i + 1) s')
    (R : Error → St → Prop)
    (hstop : j < n → ∀ s, J j s → ∃ e s', y [.int j] s = (.error e, s') ∧ (∀ v, e ≠ .next v) ∧ (∀ v, e ≠ .brk v) ∧
      (∀ v, e ≠ .ret v) ∧ R e s') :
    (j = n → ∃ s', table sbMs (k + 1) (blockName "each_below") [.int n] { c with blk := some y } st =
      (.ok (.int n), s') ∧ s'.env = st.env ∧ J n s') ∧
    (j < n → ∃ e s', table sbMs (k + 1) (blockName "each_below") [.int n] { c with blk := some y } st =
      (.error e, s') ∧ R e s') := by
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
  have hfit : ∀ i, i < n → Fits c'.mode ((i : Int) + 1) := fun i hi => by
    have := fits_nat_le hm (x := i + 1) (by omega)
    simpa using this
  -- 本体の結果についての性質
  let Q : Outcome Value → Prop := fun r =>
    (j = n → ∃ s', r = (.ok .nil, s') ∧ (∃ i, s'.env = ebEnv n i) ∧ J n s') ∧
    (j < n → ∃ e s', r = (.error e, s') ∧ (∀ v, e ≠ .ret v) ∧ R e s')
  let P : St → Prop := fun s => ∃ i, i ≤ j ∧ s.env = ebEnv n i ∧ J i s
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int m => (n - m).toNat
    | _ => 0
  have he0 : Env.set ((blockMarker, Value.bool true) :: ["n"].zip [Value.int n]) "i" (.int 0) = ebEnv n 0 := by
    simp [ebEnv, Env.set, blockMarker]
  have hW : Q (whileM (do binop .lt (← var "i") (← var "n"))
      (do let _ ← yieldM [← var "i"]; assign "i" (← binop .add (← var "i") (← lit 1))) c'
      { st with env := ebEnv n 0 }) := by
    refine whileM_of_inv' P Q μ ?step ⟨0, by omega, rfl, hJ 0 st _ h0⟩ ?μ0
    case μ0 => simp [μ, ebEnv, Env.lookup_cons, blockMarker]; omega
    case step =>
      rintro s ⟨i, hi, hse, hJi⟩
      have hli : s.env.lookup "i" = .int i := by simp [hse, ebEnv, Env.lookup_cons]
      have hln : s.env.lookup "n" = .int n := by simp [hse, ebEnv, Env.lookup_cons, blockMarker]
      refine ⟨.bool (decide ((i : Int) < n)), s, ?_, ?_, ?_⟩
      · simp [rubym, hli, hln, evalBinOp_lt]
      · intro hc
        simp only [truthy_bool, decide_eq_true_eq] at hc
        have hlt : i < n := by exact_mod_cast hc
        have hm' : List.lookup blockMarker s.env = some (.bool true) := by simp [hse, ebEnv, List.lookup, blockMarker]
        rcases Nat.lt_or_ge i j with hij | hij
        · left
          obtain ⟨v, s', hys, hse', hJ'⟩ := hstep i hij s hJi
          refine ⟨.int ((i : Int) + 1), { s' with env := ebEnv n (i + 1) }, ?_, ⟨i + 1, hij, rfl, hJ _ _ _ hJ'⟩, ?_⟩
          · simp only [RubyM.bind_run, var_run, hli, bindO_ok, yieldM_run hcb hm', hys, lit_run hc1, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int,
              hse', evalBinOp_add (hfit i hlt), liftE_ok, assign_run]
            simp [hse, ebEnv, Env.set, blockMarker]
          · simp [μ, hse, ebEnv, Env.lookup_cons]; omega
        · right
          have hij' : i = j := by omega
          subst hij'
          obtain ⟨e, s', hys, hn, hb, hr, hR⟩ := hstop (by omega) s hJi
          refine ⟨e, s', ?_, hn, hb, fun h => absurd h (by omega), fun _ => ⟨e, s', rfl, hr, hR⟩⟩
          simp only [RubyM.bind_run, var_run, hli, bindO_ok, yieldM_run hcb hm', hys, bindO_error]
      · intro hc
        simp only [truthy_bool, decide_eq_false_iff_not] at hc
        have hi' : i = n := by omega
        subst hi'
        have hjn : j = i := by omega
        subst hjn
        exact ⟨fun _ => ⟨s, rfl, ⟨j, hse⟩, hJi⟩, fun h => absurd h (by omega)⟩
  have hbody : Q (denote (table sbMs k) SearchBreak.«each_below».body c'
      { st with env := (blockMarker, .bool true) :: ["n"].zip [.int n] }) → _ := id
  rw [SearchBreak.Code.«each_below_eq»] at hbody
  simp only [SearchBreak.Code.«each_below», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, he0] at hbody
  obtain ⟨hQn, hQs⟩ := hW
  refine ⟨fun hjn => ?_, fun hjn => ?_⟩
  · obtain ⟨s', hw, ⟨i, hse⟩, hJn⟩ := hQn hjn
    have hb : denote (table sbMs k) SearchBreak.«each_below».body c'
        { st with env := (blockMarker, .bool true) :: ["n"].zip [.int n] } = (.ok (.int n), s') := by
      rw [SearchBreak.Code.«each_below_eq»]
      simp only [SearchBreak.Code.«each_below», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, he0]
      rw [hw]
      simp [hse, ebEnv, Env.lookup_cons, blockMarker, var_run]
    exact ⟨_, table_block_call (m := SearchBreak.«each_below») rfl rfl rfl rfl hb, rfl, hJ _ _ _ hJn⟩
  · obtain ⟨e, s', hw, hr, hR⟩ := hQs hjn
    have hb : denote (table sbMs k) SearchBreak.«each_below».body c'
        { st with env := (blockMarker, .bool true) :: ["n"].zip [.int n] } = (.error e, s') := by
      rw [SearchBreak.Code.«each_below_eq»]
      simp only [SearchBreak.Code.«each_below», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, he0]
      rw [hw]
      rfl
    exact ⟨e, s', table_block_call_error (m := SearchBreak.«each_below») rfl rfl rfl rfl hb hr, hR⟩

/-! ## break で早期終了する探索（`index_of`） -/

/-- `index_of` のローカル変数（`found` の値が `f`）。 -/
def ioEnv (f : Value) (b : Nat) (t : Int) : Env := [("found", f), ("xs", .ref "Array" b), ("t", .int t)]

/-- `index_of` が `each_below` に渡すブロック（`yield` で呼ばれる形）。 -/
def ioBlk (k : Nat) (c : Ctx) : Blk := yieldBlkO ["i"] ["i"]
  ((blockM ["i"] ["i"] (do
      if (← binop .eq (← dispatch (table sbMs k) (← var "xs") "[]" [← var "i"]) (← var "t")).truthy then
        let _ ← assign "found" (← var "i")
        breakM .nil
      else
        pure .nil)).body c)

/-- `index_of` のブロックの本体（`i` 番目が `t` なら `found = i` にして break）。 -/
theorem ioBlk_body (k b : Nat) (xs : List Int) (t : Int) (c : Ctx) (s : St) (i : Nat) (hi : i < xs.length)
    (ha : arrGet s.heap b = some (ints xs)) (F : List Env) :
    (blockM ["i"] ["i"] (do
      if (← binop .eq (← dispatch (table sbMs k) (← var "xs") "[]" [← var "i"]) (← var "t")).truthy then
        let _ ← assign "found" (← var "i")
        breakM .nil
      else
        pure .nil)).body c
      { s with env := bindParams (ioEnv .nil b t) ["i"] (yieldArgs ["i"] [.int i] s.heap), frames := F } =
      if xs[i] = t then
        (.error (.brk .nil), { s with env := [("found", .int i), ("i", .int i), ("xs", .ref "Array" b), ("t", .int t)], frames := F })
      else (.ok .nil, { s with env := [("i", .int i), ("found", .nil), ("xs", .ref "Array" b), ("t", .int t)], frames := F }) := by
  have hidx : arraySendO c.mode b "[]" [.int i]
      { s with env := [("i", .int i), ("found", .nil), ("xs", .ref "Array" b), ("t", .int t)], frames := F } =
      (.ok (.int xs[i]), { s with env := [("i", .int i), ("found", .nil), ("xs", .ref "Array" b), ("t", .int t)], frames := F }) := by
    rw [arr_index_run (st := { s with env := [("i", .int i), ("found", .nil), ("xs", .ref "Array" b), ("t", .int t)], frames := F })
      rfl ha, arrIndex_ints xs hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  by_cases hx : xs[i] = t
  · simp [blockM, yieldArgs, bindParams, ioEnv, Env.set, rubym, Env.lookup_cons, dispatch_array, hidx, evalBinOp_eq, hx,
      breakM_run, assign_run]
  · simp [blockM, yieldArgs, bindParams, ioEnv, Env.set, rubym, Env.lookup_cons, dispatch_array, hidx, evalBinOp_eq, hx]

/-- **`index_of`**（共通の形）: 先頭の `j` 個が `t` でなく、`j` が長さより小さければ `xs[j] = t` のとき、`index_of(xs, t)` は、
`j` が長さより小さければ `j` を、そうでなければ nil を返し、状態を変えない。繰り返しの上限は長さより大きいこと。 -/
theorem index_of_spec (k b : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St) (j : Nat) (hj : j ≤ xs.length)
    (hpre : ∀ i (hi : i < j), xs[i]'(by omega) ≠ t) (hat : ∀ h : j < xs.length, xs[j] = t)
    (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) (hm : Fits c.mode xs.length) :
    table sbMs (k + 2) "index_of" [.ref "Array" b, .int t] c st =
      (.ok (if j < xs.length then .int j else .nil), st) := by
  let E0 := ioEnv .nil b t
  let st0 : St := { st with env := E0 }
  let J : Nat → St → Prop := fun _ s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = E0 :: st.frames
  let R : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧
    s.frames = ioEnv (.int j) b t :: st.frames ∧ s.heap = st.heap ∧ s.out = st.out
  have hR := each_below_run k xs.length j c (ioBlk (k + 1) c) { st0 with frames := E0 :: st.frames } hj hfuel hm J
    (fun _ _ _ h => h) ⟨rfl, rfl, rfl⟩ ?step R ?stop
  case step =>
    rintro i hij s ⟨hsh, hso, hsf⟩
    have hi : i < xs.length := by omega
    have hne : ¬ xs[i] = t := hpre i hij
    have hb := ioBlk_body (k + 1) b xs t c s i hi (hsh ▸ ha) st.frames
    rw [ite_eq_right hne] at hb
    refine ⟨.nil, _, yieldBlkO_ok hsf (.inl hb), rfl, ⟨hsh, hso, ?_⟩⟩
    simp [E0, ioEnv, restoreVars, Env.set, List.lookup]
  case stop =>
    rintro hjl s ⟨hsh, hso, hsf⟩
    have hb := ioBlk_body (k + 1) b xs t c s j hjl (hsh ▸ ha) st.frames
    rw [ite_eq_left (hat hjl)] at hb
    refine ⟨_, _, yieldBlkO_brk hsf hb, brkOut_ne_next _ _, brkOut_ne_brk _ _, brkOut_ne_ret _ _, rfl, ?_, hsh, hso⟩
    simp [E0, ioEnv, restoreVars, Env.set, List.lookup]
  -- `each_below` を呼んだ後の、`index_of` の残り
  have hcall : ∃ v s', callBlockO (table sbMs (k + 1) (blockName "each_below") [.int xs.length]
      { c with blk := some (ioBlk (k + 1) c) }) st0 = (.ok v, s') ∧
      s'.env = (if j < xs.length then ioEnv (.int j) b t else E0) ∧ s'.heap = st.heap ∧ s'.out = st.out := by
    by_cases hjl : j < xs.length
    · obtain ⟨e, s', hs', he, hsf, hsh, hso⟩ := hR.2 hjl
      subst he
      exact ⟨_, _, callBlockO_brkOut hs' hsf, by simp [hjl], hsh, hso⟩
    · obtain ⟨s', hs', -, hsh, hso, hsf⟩ := hR.1 (by omega)
      exact ⟨_, _, callBlockO_ok hs' hsf, by simp [hjl], hsh, hso⟩
  obtain ⟨v, s', hcb, hse, hsh, hso⟩ := hcall
  refine table_call_pure (m := SearchBreak.«index_of») s' rfl rfl ?_ hso hsh
  rw [SearchBreak.Code.«index_of_eq»]
  have he : Env.set (SearchBreak.«index_of».params.zip [Value.ref "Array" b, .int t]) "found" .nil = E0 := by
    simp [SearchBreak.«index_of», E0, ioEnv, Env.set]
  have hsz : dispatch (table sbMs (k + 1)) (.ref "Array" b) "size" [] c st0 = (.ok (.int xs.length), st0) := by
    rw [dispatch_array, arr_size_run (st := st0) rfl ha, ints_length]
  simp only [SearchBreak.Code.«index_of», RubyM.bind_run, bindO_ok, assign_run, var_run, he]
  rw [show ({ st with env := E0 } : St) = st0 from rfl, show E0.lookup "xs" = .ref "Array" b from rfl, hsz]
  simp only [bindO_ok, callBlockM_run]
  show bindO (callBlockO (table sbMs (k + 1) (blockName "each_below") [.int xs.length]
    { c with blk := some (ioBlk (k + 1) c) }) st0) (fun _ st' => (.ok (st'.env.lookup "found"), st')) = _
  rw [hcb, bindO_ok, hse]
  by_cases hjl : j < xs.length
  · simp [hjl, ioEnv, Env.lookup_cons]
  · simp [hjl, E0, ioEnv, Env.lookup_cons]

/-- **`break` で早期終了する探索**: `t` が `xs` の `j` 番目に初めて現れるなら、`index_of(xs, t)` は `j` を返し、状態を変えない。 -/
theorem index_of_found (k b : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St) (j : Nat) (hj : j < xs.length)
    (hx : xs[j] = t) (hpre : ∀ i (hi : i < j), xs[i]'(by omega) ≠ t)
    (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) (hm : Fits c.mode xs.length) :
    table sbMs (k + 2) "index_of" [.ref "Array" b, .int t] c st = (.ok (.int j), st) := by
  rw [index_of_spec k b xs t c st j (by omega) hpre (fun _ => hx) ha hfuel hm, ite_eq_left hj]

/-- `t` が `xs` に現れなければ、`index_of(xs, t)` は nil を返し、状態を変えない。 -/
theorem index_of_missing (k b : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St)
    (hnone : ∀ i (hi : i < xs.length), xs[i] ≠ t)
    (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) (hm : Fits c.mode xs.length) :
    table sbMs (k + 2) "index_of" [.ref "Array" b, .int t] c st = (.ok .nil, st) := by
  rw [index_of_spec k b xs t c st xs.length (Nat.le_refl _) hnone (fun h => absurd h (Nat.lt_irrefl _)) ha hfuel hm,
    ite_eq_right (Nat.lt_irrefl _)]

/-! ## block_given? で分岐するメソッド（`sum_below`） -/

/-- `g 0 + g 1 + ... + g (m - 1)`。 -/
def psum (g : Nat → Int) (m : Nat) : Int := ((List.range m).map g).sum

theorem psum_zero (g : Nat → Int) : psum g 0 = 0 := rfl

theorem psum_succ (g : Nat → Int) (m : Nat) : psum g (m + 1) = psum g m + g m := by
  simp [psum, List.range_succ, List.sum_append]

/-- `sum_below` が `each_below` に渡すブロック。 -/
def sbBlk : Block := blockM ["i"] ["i"] (do
  if (← blockGivenM).truthy then
    assign "s" (← binop .add (← var "s") (← yieldM [← var "i"]))
  else
    assign "s" (← binop .add (← var "s") (← var "i")))

/-- `sum_below` のローカル変数（ブロックを渡したとき。途中の和が `a`）。 -/
def sbEnv (n : Nat) (a : Int) : Env := [("s", .int a), (blockMarker, .bool true), ("n", .int n)]

/-- **`block_given?` で分岐するメソッド（ブロックあり）**: ブロック `y` が整数の関数 `g` のようにふるまう（`i` で呼ぶと、
状態を変えずに `g i` を返す）なら、`sum_below(n) { ... }` は `g 0 + ... + g (n - 1)` を返し、状態を変えない。
`y` についての仮定は、`frames` とヒープが呼び出し前のままの状態についてだけ。途中の和が Integer の範囲に収まること。 -/
theorem sum_below_block (k n : Nat) (g : Nat → Int) (c : Ctx) (y : Blk) (st : St)
    (hfuel : n < c.fuel) (hm : Fits c.mode n) (hfit : ∀ m, m ≤ n → Fits c.mode (psum g m))
    (hy : ∀ i, i < n → ∀ s : St, s.frames = st.frames → s.heap = st.heap → y [.int i] s = (.ok (.int (g i)), s)) :
    ∃ s', table sbMs (k + 2) (blockName "sum_below") [.int n] { c with blk := some y } st = (.ok (.int (psum g n)), s') ∧
      s' = st := by
  obtain ⟨c', hc'⟩ : ∃ c' : Ctx, c' = { c with blk := some y } := ⟨_, rfl⟩
  rw [← hc']
  have hmode : c'.mode = c.mode := by rw [hc']
  have hcf : c'.fuel = c.fuel := by rw [hc']
  have hcb : c'.blk = some y := by rw [hc']
  rw [← hmode] at hm hfit
  rw [← hcf] at hfuel
  clear hc'
  have hc0 : Fits c'.mode 0 := fits_of_le (by decide) (by decide)
  let st0 : St := { st with env := sbEnv n 0 }
  let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = sbEnv n (psum g i) :: st.frames
  let Yb : Blk := yieldBlkO sbBlk.ps sbBlk.ls (sbBlk.body c')
  have hR := each_below_run (k + 0) n n c' Yb { st0 with frames := st0.env :: st.frames } (Nat.le_refl _) hfuel hm J
    (fun _ _ _ h => h) ⟨rfl, rfl, rfl⟩ ?step (fun _ _ => False) (fun h => absurd h (Nat.lt_irrefl _))
  case step =>
    rintro i hi s ⟨hsh, hso, hsf⟩
    have hadd : Fits c'.mode (psum g i + g i) := by rw [← psum_succ]; exact hfit _ hi
    have hm' : List.lookup blockMarker ((sbEnv n (psum g i)).set "i" (.int i)) = some (.bool true) := by
      simp [sbEnv, Env.set, List.lookup, blockMarker]
    have hb : sbBlk.body c'
        { s with env := bindParams (sbEnv n (psum g i)) ["i"] (yieldArgs ["i"] [.int i] s.heap), frames := st.frames } =
        (.ok (.int (psum g i + g i)),
          { s with env := ((sbEnv n (psum g i)).set "i" (.int i)).set "s" (.int (psum g i + g i)), frames := st.frames }) := by
      have hbp : bindParams (sbEnv n (psum g i)) ["i"] (yieldArgs ["i"] [.int i] s.heap) = (sbEnv n (psum g i)).set "i" (.int i) := by
        simp [bindParams, yieldArgs]
      rw [hbp]
      simp only [sbBlk, blockM, RubyM.bind_run, blockGivenM_run, hm', bindO_ok, Option.isSome_some, truthy_bool, ite_true, var_run]
      rw [yieldM_run hcb (st := { s with env := (sbEnv n (psum g i)).set "i" (.int i), frames := st.frames }) hm',
        Env.lookup_set_self, hy i hi { s with env := (sbEnv n (psum g i)).set "i" (.int i), frames := st.frames } rfl hsh]
      have hls : Env.lookup ((sbEnv n (psum g i)).set "i" (.int i)) "s" = .int (psum g i) := by
        simp [sbEnv, Env.set, Env.lookup_cons, blockMarker]
      simp only [Env.lookup_set_self, bindO_ok, hls, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_add hadd, liftE_ok, assign_run]
    refine ⟨_, _, yieldBlkO_ok hsf (.inl hb), rfl, ⟨hsh, hso, ?_⟩⟩
    simp [sbBlk, blockM, sbEnv, restoreVars, Env.set, List.lookup, blockMarker, psum_succ]
  obtain ⟨s', hs', -, hsh, hso, hsf⟩ := hR.1 rfl
  have hcb' := callBlockO_ok (st := st0) hs' hsf
  have hbody : denote (table sbMs (k + 1)) SearchBreak.«sum_below».body c'
      { st with env := (blockMarker, .bool true) :: SearchBreak.«sum_below».params.zip [.int n] } =
      (.ok (.int (psum g n)), { s' with env := sbEnv n (psum g n), frames := st.frames }) := by
    rw [SearchBreak.Code.«sum_below_eq»]
    have he : Env.set ((blockMarker, Value.bool true) :: SearchBreak.«sum_below».params.zip [.int n]) "s" (.int 0) = sbEnv n 0 := by
      simp [SearchBreak.«sum_below», sbEnv, Env.set, blockMarker]
    simp only [SearchBreak.Code.«sum_below», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, var_run, he]
    rw [show (sbEnv n 0).lookup "n" = .int n by simp [sbEnv, Env.lookup_cons, blockMarker]]
    simp only [bindO_ok, callBlockM_run]
    show bindO (callBlockO (table sbMs (k + 1) (blockName "each_below") [.int n] { c' with blk := some Yb }) st0)
      (fun _ st' => (.ok (st'.env.lookup "s"), st')) = _
    rw [hcb', bindO_ok]
    simp [sbEnv, Env.lookup_cons]
  refine ⟨_, table_block_call (m := SearchBreak.«sum_below») rfl rfl rfl rfl hbody, ?_⟩
  cases st; cases s'; simp_all

/-- `sum_below` と `odd_sum` のローカル変数（ブロックなしで呼んだとき。途中の和が `a`）。 -/
def plainEnv (n : Nat) (a : Int) : Env := [("s", .int a), ("n", .int n)]

/-- **`block_given?` で分岐するメソッド（ブロックなし）**: `sum_below(n)` は `0 + 1 + ... + (n - 1)` を返し、状態を変えない。 -/
theorem sum_below_plain (k n : Nat) (c : Ctx) (st : St)
    (hfuel : n < c.fuel) (hm : Fits c.mode n) (hfit : ∀ m, m ≤ n → Fits c.mode (psum (fun i => i) m)) :
    table sbMs (k + 2) "sum_below" [.int n] c st = (.ok (.int (psum (fun i => i) n)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let st0 : St := { st with env := plainEnv n 0 }
  let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧
    s.frames = plainEnv n (psum (fun i => i) i) :: st.frames
  let Yb : Blk := yieldBlkO sbBlk.ps sbBlk.ls (sbBlk.body c)
  have hR := each_below_run k n n c Yb { st0 with frames := st0.env :: st.frames } (Nat.le_refl _) hfuel hm J
    (fun _ _ _ h => h) ⟨rfl, rfl, rfl⟩ ?step (fun _ _ => False) (fun h => absurd h (Nat.lt_irrefl _))
  case step =>
    rintro i hi s ⟨hsh, hso, hsf⟩
    have hadd : Fits c.mode (psum (fun i => i) i + i) := by
      have := hfit (i + 1) hi; rwa [psum_succ] at this
    have hb : sbBlk.body c
        { s with env := bindParams (plainEnv n (psum (fun i => i) i)) ["i"] (yieldArgs ["i"] [.int i] s.heap), frames := st.frames } =
        (.ok (.int (psum (fun i => i) i + i)),
          { s with env := ((plainEnv n (psum (fun i => i) i)).set "i" (.int i)).set "s" (.int (psum (fun i => i) i + i)), frames := st.frames }) := by
      simp [sbBlk, blockM, bindParams, yieldArgs, plainEnv, Env.set, List.lookup, blockMarker, rubym, blockGivenM_run,
        Env.lookup_cons, evalBinOp_add hadd]
    refine ⟨_, _, yieldBlkO_ok hsf (.inl hb), rfl, ⟨hsh, hso, ?_⟩⟩
    simp [sbBlk, blockM, plainEnv, restoreVars, Env.set, List.lookup, psum_succ]
  obtain ⟨s', hs', -, hsh, hso, hsf⟩ := hR.1 rfl
  have hcb' := callBlockO_ok (st := st0) hs' hsf
  refine table_call_pure (m := SearchBreak.«sum_below») { s' with env := plainEnv n (psum (fun i => i) n), frames := st.frames }
    rfl rfl ?_ hso hsh
  rw [SearchBreak.Code.«sum_below_eq»]
  have he : Env.set (SearchBreak.«sum_below».params.zip [.int n]) "s" (.int 0) = plainEnv n 0 := by
    simp [SearchBreak.«sum_below», plainEnv, Env.set]
  simp only [SearchBreak.Code.«sum_below», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, var_run, he]
  rw [show (plainEnv n 0).lookup "n" = .int n by simp [plainEnv, Env.lookup_cons]]
  simp only [bindO_ok, callBlockM_run]
  show bindO (callBlockO (table sbMs (k + 1) (blockName "each_below") [.int n] { c with blk := some Yb }) st0)
    (fun _ st' => (.ok (st'.env.lookup "s"), st')) = _
  rw [hcb', bindO_ok]
  simp [plainEnv, Env.lookup_cons]

/-- `0 + 1 + ... + (n - 1)` の2倍は `n * (n - 1)`。 -/
theorem psum_id_two (n : Nat) : 2 * psum (fun i => (i : Int)) n = n * ((n : Int) - 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [psum_succ, Int.mul_add, ih]; push_cast; grind

/-! ## next で飛ばす和（`odd_sum`） -/

/-- `odd_sum` が `each_below` に渡すブロック。 -/
def odBlk : Block := blockM ["i"] ["i"] (do
  let _ ← if (← binop .eq (← binop .mod (← var "i") (← lit 2)) (← lit 0)).truthy then (do
      nextM .nil
    ) else (do
      pure .nil
    )
  assign "s" (← binop .add (← var "s") (← var "i")))

/-- 奇数なら `i`、偶数なら 0。 -/
def oddPart (i : Nat) : Int := if i % 2 = 1 then i else 0

/-- **`next` で偶数を飛ばす和**: `odd_sum(n)` は `0` から `n - 1` までの奇数の和を返し、状態を変えない。 -/
theorem odd_sum_spec (k n : Nat) (c : Ctx) (st : St)
    (hfuel : n < c.fuel) (hm : Fits c.mode n) (hfit : ∀ m, m ≤ n → Fits c.mode (psum oddPart m)) :
    table sbMs (k + 2) "odd_sum" [.int n] c st = (.ok (.int (psum oddPart n)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc2 : Fits c.mode 2 := fits_of_le (by decide) (by decide)
  let st0 : St := { st with env := plainEnv n 0 }
  let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧
    s.frames = plainEnv n (psum oddPart i) :: st.frames
  let Yb : Blk := yieldBlkO odBlk.ps odBlk.ls (odBlk.body c)
  have hR := each_below_run k n n c Yb { st0 with frames := st0.env :: st.frames } (Nat.le_refl _) hfuel hm J
    (fun _ _ _ h => h) ⟨rfl, rfl, rfl⟩ ?step (fun _ _ => False) (fun h => absurd h (Nat.lt_irrefl _))
  case step =>
    rintro i hi s ⟨hsh, hso, hsf⟩
    have hmod : (i : Int).fmod 2 = ((i % 2 : Nat) : Int) := by
      rw [Int.fmod_eq_emod_of_nonneg _ (by decide)]; omega
    have hmodfit : Fits c.mode ((i : Int).fmod 2) := by
      rw [hmod]; exact fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega)
    by_cases hodd : i % 2 = 1
    · have hadd : Fits c.mode (psum oddPart i + i) := by
        have := hfit (i + 1) hi; rwa [psum_succ, oddPart, ite_eq_left hodd] at this
      have hb : odBlk.body c
          { s with env := bindParams (plainEnv n (psum oddPart i)) ["i"] (yieldArgs ["i"] [.int i] s.heap), frames := st.frames } =
          (.ok (.int (psum oddPart i + i)),
            { s with env := ((plainEnv n (psum oddPart i)).set "i" (.int i)).set "s" (.int (psum oddPart i + i)), frames := st.frames }) := by
        simp [odBlk, blockM, bindParams, yieldArgs, plainEnv, Env.set, rubym, Env.lookup_cons, evalBinOp_add hadd,
          evalBinOp_mod (show (2 : Int) ≠ 0 by decide) hmodfit, evalBinOp_eq, hmod, hodd]
      refine ⟨_, _, yieldBlkO_ok hsf (.inl hb), rfl, ⟨hsh, hso, ?_⟩⟩
      simp [odBlk, blockM, plainEnv, restoreVars, Env.set, List.lookup, psum_succ, oddPart, hodd]
    · have heven : i % 2 = 0 := by omega
      have hb : odBlk.body c
          { s with env := bindParams (plainEnv n (psum oddPart i)) ["i"] (yieldArgs ["i"] [.int i] s.heap), frames := st.frames } =
          (.error (.next .nil),
            { s with env := (plainEnv n (psum oddPart i)).set "i" (.int i), frames := st.frames }) := by
        simp [odBlk, blockM, bindParams, yieldArgs, plainEnv, Env.set, rubym, Env.lookup_cons,
          evalBinOp_mod (show (2 : Int) ≠ 0 by decide) hmodfit, evalBinOp_eq, hmod, heven, nextM_run]
      refine ⟨_, _, yieldBlkO_ok hsf (.inr hb), rfl, ⟨hsh, hso, ?_⟩⟩
      simp [odBlk, blockM, plainEnv, restoreVars, Env.set, List.lookup, psum_succ, oddPart, heven]
  obtain ⟨s', hs', -, hsh, hso, hsf⟩ := hR.1 rfl
  have hcb' := callBlockO_ok (st := st0) hs' hsf
  refine table_call_pure (m := SearchBreak.«odd_sum») { s' with env := plainEnv n (psum oddPart n), frames := st.frames }
    rfl rfl ?_ hso hsh
  rw [SearchBreak.Code.«odd_sum_eq»]
  have he : Env.set (SearchBreak.«odd_sum».params.zip [.int n]) "s" (.int 0) = plainEnv n 0 := by
    simp [SearchBreak.«odd_sum», plainEnv, Env.set]
  simp only [SearchBreak.Code.«odd_sum», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, var_run, he]
  rw [show (plainEnv n 0).lookup "n" = .int n by simp [plainEnv, Env.lookup_cons]]
  simp only [bindO_ok, callBlockM_run]
  show bindO (callBlockO (table sbMs (k + 1) (blockName "each_below") [.int n] { c with blk := some Yb }) st0)
    (fun _ st' => (.ok (st'.env.lookup "s"), st')) = _
  rw [hcb', bindO_ok]
  simp [plainEnv, Env.lookup_cons]

end SpinelSem.Specs.SearchBreak
