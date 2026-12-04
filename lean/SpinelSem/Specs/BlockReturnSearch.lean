import SpinelSem.SpecSupport
import SpinelSem.FromRuby.BlockReturnSearch
import SpinelSem.BlockReturnLemmas
import SpinelSem.BlockCtlLemmas

/-!
# tests/programs/block_return_search.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`BlockReturnSearch.Code.<メソッド名>`）と、
それが評価器と一致すること（`BlockReturnSearch.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/BlockReturnSearch.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.BlockReturnSearch

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/block_return_search.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel BlockReturnSearch.program =
      { stdout := "3\n\n21\n50\n100\n0\n1200\n-1200\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem SpinelSem.FromRuby

/-!
### BalasRuby 段階14: ブロックの中の return・`&blk` に渡すブロックの break・Integer の桁数つきの丸めの定理

`tests/programs/block_return_search.rb` を Ruby のまま書き、仕様をここで証明する（docs/decisions/2026-12-01-block-return.md）。
流れは段階1〜13と同じで、翻訳した Lean のコード（`FromRuby/BlockReturnSearch.lean` の `Code`）について示す。

- `each_below_run`: 段階7（`Specs/SearchBreak.lean`）と同じ `each_below` の高階の仕様（このファイルのメソッド表で言い直したもの）
- `index_of_found` / `index_of_missing`: **ブロックの中の `return` で早期に戻る探索**。`each_below` に渡したブロックの
  `return i` が、`each_below` を通り抜けて `index_of` の値になる。`t` が最初に現れる位置を返し、なければ nil
- `bounded_call`: **`&blk` に渡したブロックの `break`**。`apply_plus1(x) { |y| break cap if y > cap; y * 2 }` は、
  `x > cap` なら `apply_plus1` の `+ 1` を飛ばして `cap`、そうでなければ `2x + 1`
- `round_gap_call`: `n.ceil(-2) - n.floor(-2)` は、n が 100 の倍数なら 0、そうでなければ 100（両モード。Spinel モードでは
  切り上げ・切り捨てた値が int64 に収まること）
- `program_output`: ファイル全体の出力（両モード）
-/

/-- block_return_search.rb のメソッド表（トップレベルの `def` は、後に書いたものが先頭）。 -/
def brMs : Methods := [BlockReturnSearch.«round_gap», BlockReturnSearch.«bounded», BlockReturnSearch.«apply_plus1»,
  BlockReturnSearch.«index_of», BlockReturnSearch.«each_below»]

example : blockTarget? brMs (blockName "each_below") = some "each_below" := by rfl
example : brMs.find? (blockName "each_below") = none := by rfl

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
    (j = n → ∃ s', table brMs (k + 1) (blockName "each_below") [.int n] { c with blk := some y } st =
      (.ok (.int n), s') ∧ s'.env = st.env ∧ J n s') ∧
    (j < n → ∃ e s', table brMs (k + 1) (blockName "each_below") [.int n] { c with blk := some y } st =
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
  have hbody : Q (denote (table brMs k) BlockReturnSearch.«each_below».body c'
      { st with env := (blockMarker, .bool true) :: ["n"].zip [.int n] }) → _ := id
  rw [BlockReturnSearch.Code.«each_below_eq»] at hbody
  simp only [BlockReturnSearch.Code.«each_below», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, he0] at hbody
  obtain ⟨hQn, hQs⟩ := hW
  refine ⟨fun hjn => ?_, fun hjn => ?_⟩
  · obtain ⟨s', hw, ⟨i, hse⟩, hJn⟩ := hQn hjn
    have hb : denote (table brMs k) BlockReturnSearch.«each_below».body c'
        { st with env := (blockMarker, .bool true) :: ["n"].zip [.int n] } = (.ok (.int n), s') := by
      rw [BlockReturnSearch.Code.«each_below_eq»]
      simp only [BlockReturnSearch.Code.«each_below», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, he0]
      rw [hw]
      simp [hse, ebEnv, Env.lookup_cons, blockMarker, var_run]
    exact ⟨_, table_block_call (m := BlockReturnSearch.«each_below») rfl rfl rfl rfl hb, rfl, hJ _ _ _ hJn⟩
  · obtain ⟨e, s', hw, hr, hR⟩ := hQs hjn
    have hb : denote (table brMs k) BlockReturnSearch.«each_below».body c'
        { st with env := (blockMarker, .bool true) :: ["n"].zip [.int n] } = (.error e, s') := by
      rw [BlockReturnSearch.Code.«each_below_eq»]
      simp only [BlockReturnSearch.Code.«each_below», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run, he0]
      rw [hw]
      rfl
    exact ⟨e, s', table_block_call_error (m := BlockReturnSearch.«each_below») rfl rfl rfl rfl hb hr, hR⟩

/-! ## ブロックの中の return で早期に戻る探索（`index_of`） -/

/-- `index_of` のローカル変数（引数だけ）。 -/
def ioEnv (b : Nat) (t : Int) : Env := [("xs", .ref "Array" b), ("t", .int t)]

/-- `index_of` が `each_below` に渡すブロックの本体（`blockM` の中身）。 -/
def ioBody (k : Nat) : RubyM Value := do
  if (← binop .eq (← dispatch (table brMs k) (← var "xs") "[]" [← var "i"]) (← var "t")).truthy then
    returnM (← var "i")
  else
    pure .nil

/-- `index_of` のブロックの本体: `i` 番目が `t` なら `return i`、そうでなければ nil。 -/
theorem ioBody_run (k b : Nat) (xs : List Int) (t : Int) (c : Ctx) (s : St) (i : Nat) (hi : i < xs.length)
    (ha : arrGet s.heap b = some (ints xs)) (F : List Env) :
    ioBody k c { s with env := bindParams (ioEnv b t) ["i"] (yieldArgs ["i"] [.int i] s.heap), frames := F } =
      if xs[i] = t then
        (.error (.ret (.int i)), { s with env := ("i", .int i) :: ioEnv b t, frames := F })
      else (.ok .nil, { s with env := ("i", .int i) :: ioEnv b t, frames := F }) := by
  have hidx : arraySendO c.mode b "[]" [.int i] { s with env := [("i", .int i), ("xs", .ref "Array" b), ("t", .int t)], frames := F } =
      (.ok (.int xs[i]), { s with env := [("i", .int i), ("xs", .ref "Array" b), ("t", .int t)], frames := F }) := by
    rw [arr_index_run (st := { s with env := [("i", .int i), ("xs", .ref "Array" b), ("t", .int t)], frames := F }) rfl ha,
      arrIndex_ints xs hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  by_cases hx : xs[i] = t
  · simp [ioBody, yieldArgs, bindParams, ioEnv, Env.set, rubym, Env.lookup_cons, dispatch_array, hidx, evalBinOp_eq, hx,
      returnM_run]
  · simp [ioBody, yieldArgs, bindParams, ioEnv, Env.set, rubym, Env.lookup_cons, dispatch_array, hidx, evalBinOp_eq, hx]

/-- **`index_of`**（共通の形）: 先頭の `j` 個が `t` でなく、`j` が長さより小さければ `xs[j] = t` のとき、`index_of(xs, t)` は、
`j` が長さより小さければ `j` を、そうでなければ nil を返し、状態を変えない。`j` 番目で見つけたときは、ブロックの中の
`return j` が `each_below` を抜けて `index_of` の値になる。繰り返しの上限は長さより大きいこと。 -/
theorem index_of_spec (k b : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St) (j : Nat) (hj : j ≤ xs.length)
    (hpre : ∀ i (hi : i < j), xs[i]'(by omega) ≠ t) (hat : ∀ h : j < xs.length, xs[j] = t)
    (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) (hm : Fits c.mode xs.length) :
    table brMs (k + 2) "index_of" [.ref "Array" b, .int t] c st =
      (.ok (if j < xs.length then .int j else .nil), st) := by
  let E0 := ioEnv b t
  let st0 : St := { st with env := E0 }
  let Y : Blk := yieldBlkO ["i"] ["i"] (ioBody (k + 1) c)
  let J : Nat → St → Prop := fun _ s => s.heap = st.heap ∧ s.out = st.out ∧ s.frames = E0 :: st.frames
  let R : Error → St → Prop := fun e s => e = .retOut st.frames.length (.int j) ∧ s.heap = st.heap ∧ s.out = st.out
  have hR := each_below_run k xs.length j c Y { st0 with frames := E0 :: st.frames } hj hfuel hm J
    (fun _ _ _ h => h) ⟨rfl, rfl, rfl⟩ ?step R ?stop
  case step =>
    rintro i hij s ⟨hsh, hso, hsf⟩
    have hi : i < xs.length := by omega
    have hne : ¬ xs[i] = t := hpre i hij
    have hb := ioBody_run (k + 1) b xs t c s i hi (hsh ▸ ha) st.frames
    rw [ite_eq_right hne] at hb
    refine ⟨.nil, _, yieldBlkO_ok hsf (.inl hb), rfl, ⟨hsh, hso, ?_⟩⟩
    simp [E0, ioEnv, restoreVars, Env.set, List.lookup]
  case stop =>
    rintro hjl s ⟨hsh, hso, hsf⟩
    have hb := ioBody_run (k + 1) b xs t c s j hjl (hsh ▸ ha) st.frames
    rw [ite_eq_left (hat hjl)] at hb
    exact ⟨_, _, yieldBlkO_ret hsf hb, retOut_ne_next _ _, retOut_ne_brk _ _, retOut_ne_ret _ _, rfl, hsh, hso⟩
  -- `index_of` の本体
  have hsz : dispatch (table brMs (k + 1)) (.ref "Array" b) "size" [] c st0 = (.ok (.int xs.length), st0) := by
    rw [dispatch_array, arr_size_run (st := st0) rfl ha, ints_length]
  have hbody : ∃ st2, (denote (table brMs (k + 1)) BlockReturnSearch.«index_of».body c
      { st with env := BlockReturnSearch.«index_of».params.zip [.ref "Array" b, .int t] } =
        (.ok (if j < xs.length then .int j else .nil), st2) ∨
      denote (table brMs (k + 1)) BlockReturnSearch.«index_of».body c
      { st with env := BlockReturnSearch.«index_of».params.zip [.ref "Array" b, .int t] } =
        (.error (.ret (if j < xs.length then .int j else .nil)), st2)) ∧ st2.out = st.out ∧ st2.heap = st.heap := by
    have he : BlockReturnSearch.«index_of».params.zip [Value.ref "Array" b, .int t] = E0 := rfl
    have hrun : ∀ r, callBlockO (table brMs (k + 1) (blockName "each_below") [.int xs.length] { c with blk := some Y }) st0 = r →
        denote (table brMs (k + 1)) BlockReturnSearch.«index_of».body c
          { st with env := BlockReturnSearch.«index_of».params.zip [.ref "Array" b, .int t] } =
          bindO r (fun _ st' => (.ok .nil, st')) := by
      intro r hr
      rw [BlockReturnSearch.Code.«index_of_eq»]
      simp only [BlockReturnSearch.Code.«index_of», RubyM.bind_run, var_run, he, bindO_ok]
      rw [show ({ st with env := E0 } : St) = st0 from rfl, show E0.lookup "xs" = .ref "Array" b from rfl, hsz]
      simp only [bindO_ok, callBlockM_run]
      rw [← hr]
      rfl
    by_cases hjl : j < xs.length
    · obtain ⟨e, s', hs', he, hsh, hso⟩ := hR.2 hjl
      subst he
      refine ⟨s', .inr ?_, hso, hsh⟩
      rw [hrun _ (callBlockO_retOut hs'), bindO_error, ite_eq_left hjl]
    · obtain ⟨s', hs', -, hsh, hso, hsf⟩ := hR.1 (by omega)
      refine ⟨{ s' with env := E0, frames := st.frames }, .inl ?_, hso, hsh⟩
      rw [hrun _ (callBlockO_ok hs' hsf), bindO_ok, ite_eq_right hjl]
  exact table_call_ret_pure rfl rfl hbody

/-- **ブロックの中の `return` で早期に戻る探索**: `t` が `xs` の `j` 番目に初めて現れるなら、`index_of(xs, t)` は `j` を返し、
状態を変えない。 -/
theorem index_of_found (k b : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St) (j : Nat) (hj : j < xs.length)
    (hx : xs[j] = t) (hpre : ∀ i (hi : i < j), xs[i]'(by omega) ≠ t)
    (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) (hm : Fits c.mode xs.length) :
    table brMs (k + 2) "index_of" [.ref "Array" b, .int t] c st = (.ok (.int j), st) := by
  rw [index_of_spec k b xs t c st j (by omega) hpre (fun _ => hx) ha hfuel hm, ite_eq_left hj]

/-- `t` が `xs` に現れなければ、`index_of(xs, t)` は nil を返し、状態を変えない。 -/
theorem index_of_missing (k b : Nat) (xs : List Int) (t : Int) (c : Ctx) (st : St)
    (hnone : ∀ i (hi : i < xs.length), xs[i] ≠ t)
    (ha : arrGet st.heap b = some (ints xs)) (hfuel : xs.length < c.fuel) (hm : Fits c.mode xs.length) :
    table brMs (k + 2) "index_of" [.ref "Array" b, .int t] c st = (.ok .nil, st) := by
  rw [index_of_spec k b xs t c st xs.length (Nat.le_refl _) hnone (fun h => absurd h (Nat.lt_irrefl _)) ha hfuel hm,
    ite_eq_right (Nat.lt_irrefl _)]

/-! ## `&blk` に渡したブロックの break（`bounded`） -/

/-- `bounded` が `apply_plus1` に渡すブロックの本体 `break cap if y > cap; y * 2`（`cap` はとらえた変数）。 -/
def bBody : Expr :=
  .seq (.ite (.binop .gt (.var "y") (.cvar "cap")) (.brk (.cvar "cap")) .nil) (.binop .mul (.var "y") (.int 2))

/-- `bounded` がヒープに足すもの（番地 `h` から）: `cap` のセルと、ブロックの Proc。 -/
def bHeap (h : Nat) (cap : Int) : Heap := [.cell (.int cap), .proc false ["y"] bBody [("cap", .ref "%cell" h)]]

theorem br_call_find : brMs.find? procCallName = none := rfl
theorem br_call_bt : blockTarget? brMs procCallName = none := rfl
theorem br_call_pt : procArgTarget? brMs procCallName = none := rfl
theorem br_pa_find : brMs.find? (procArgName "apply_plus1") = none := rfl
theorem br_pa_bt : blockTarget? brMs (procArgName "apply_plus1") = none := rfl
theorem br_pa_pt : procArgTarget? brMs (procArgName "apply_plus1") = some "apply_plus1" := rfl

/-- ブロックの Proc の本体: `y > cap` なら `break cap`、そうでなければ `y * 2`。 -/
theorem bBody_run (k : Nat) (c : Ctx) (s : St) (x cap : Int) {a : Nat} (ha : s.heap[a]? = some (.cell (.int cap)))
    (hfit : x ≤ cap → Fits c.mode (x * 2)) :
    denote (table brMs k) bBody c { s with env := [("y", .int x), ("cap", .ref "%cell" a)] } =
      if cap < x then (.error (.brk (.int cap)), { s with env := [("y", .int x), ("cap", .ref "%cell" a)] })
      else (.ok (.int (x * 2)), { s with env := [("y", .int x), ("cap", .ref "%cell" a)] }) := by
  have hc2 : Fits c.mode 2 := fits_of_le (by decide) (by decide)
  have hcr : cellRead s.heap (.ref "%cell" a) = .int cap := cellRead_cell ha
  by_cases hx : cap < x
  · simp [bBody, denote, rubym, cvar_run, Env.lookup_cons, hcr, evalBinOp_gt, hx, breakM_run]
  · have hf := hfit (by omega)
    simp [bBody, denote, rubym, cvar_run, Env.lookup_cons, hcr, evalBinOp_gt, hx, lit_run hc2, evalBinOp_mul hf]

/-- **`&blk` に渡したブロックの `break`**: `bounded(x, cap)` は、`x > cap` ならブロックの `break cap` で `apply_plus1` の
呼び出しを（`+ 1` をせずに）`cap` で終え、そうでなければ `2x + 1` を返す。ヒープの末尾に `cap` のセルとブロックの Proc を置き、
出力とローカル変数は変えない。`x ≤ cap` のときは `2x + 1` が Integer の範囲に収まること。 -/
theorem bounded_call (k : Nat) (c : Ctx) (st : St) (x cap : Int) (hfit : x ≤ cap → Fits c.mode (x * 2 + 1)) :
    table brMs (k + 3) "bounded" [.int x, .int cap] c st =
      (.ok (.int (if cap < x then cap else x * 2 + 1)), { st with heap := st.heap ++ bHeap st.heap.length cap }) := by
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hfit2 : x ≤ cap → Fits c.mode (x * 2) := fun h => by
    rcases hfit h with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · right; simp only [int64Min, int64Max] at h1 h2 ⊢; omega
  let h := st.heap.length
  let H : Heap := st.heap ++ bHeap h cap
  let pv : Value := .ref "Proc" (h + 1)
  -- Proc を作った後の状態
  let st2 : St := { st with env := [("cap", .ref "%cell" h), ("x", .int x)], heap := H }
  have hcell : H[h]? = some (.cell (.int cap)) := by simp [H, h, bHeap]
  have hproc : H[h + 1]? = some (.proc false ["y"] bBody [("cap", .ref "%cell" h)]) := by
    simp [H, h, bHeap, List.getElem?_append_right]
  -- `apply_plus1` の本体の中の状態
  let st3 : St := { st2 with env := [("b", pv), ("n", .int x)] }
  have hpc : ∀ s : St, s.heap = H →
      table brMs (k + 1) procCallName [pv, .int x] c s =
        if cap < x then (.error (.brkProc (h + 1) (.int cap)), { s with env := [("y", .int x), ("cap", .ref "%cell" h)] })
        else (.ok (.int (x * 2)), s) := by
    intro s hs
    have hb := bBody_run k c s x cap (a := h) (hs ▸ hcell) hfit2
    have hbp : bindParams [("cap", .ref "%cell" h)] ["y"] (yieldArgs ["y"] [.int x] s.heap) =
        [("y", .int x), ("cap", .ref "%cell" h)] := by
      simp [bindParams, yieldArgs, Env.set]
    by_cases hx : cap < x
    · rw [ite_eq_left hx] at hb ⊢
      rw [← hbp] at hb
      exact table_proc_call_brk br_call_find br_call_bt br_call_pt (hs ▸ hproc) hb
    · rw [ite_eq_right hx] at hb ⊢
      rw [← hbp] at hb
      rw [table_proc_call br_call_find br_call_bt br_call_pt (hs ▸ hproc) hb]
  have hap : table brMs (k + 2) (procArgName "apply_plus1") [pv, .int x] c st2 =
      if cap < x then (.error (.brkProc (h + 1) (.int cap)), { st3 with env := [("y", .int x), ("cap", .ref "%cell" h)] })
      else (.ok (.int (x * 2 + 1)), st2) := by
    have hpcs := hpc st3 rfl
    have hb : denote (table brMs (k + 1)) BlockReturnSearch.«apply_plus1».body c st3 =
        if cap < x then (.error (.brkProc (h + 1) (.int cap)), { st3 with env := [("y", .int x), ("cap", .ref "%cell" h)] })
        else (.ok (.int (x * 2 + 1)), st3) := by
      rw [BlockReturnSearch.Code.«apply_plus1_eq»]
      simp only [BlockReturnSearch.Code.«apply_plus1», RubyM.bind_run, var_run]
      rw [show st3.env.lookup "b" = pv from rfl, bindO_ok]
      simp only [show st3.env.lookup "n" = .int x from rfl, bindO_ok]
      rw [show dispatch (table brMs (k + 1)) pv "call" [.int x] c st3 = table brMs (k + 1) procCallName [pv, .int x] c st3
        from dispatch_proc _ _ _, hpcs]
      by_cases hx : cap < x
      · simp [hx]
      · simp [hx, lit_run hc1, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_add (hfit (by omega)), liftE_ok]
    by_cases hx : cap < x
    · rw [ite_eq_left hx] at hb ⊢
      exact table_procArg_call_error br_pa_find br_pa_bt br_pa_pt rfl rfl rfl rfl hb
    · rw [ite_eq_right hx] at hb ⊢
      rw [table_procArg_call br_pa_find br_pa_bt br_pa_pt rfl rfl rfl rfl hb]
  have hbody : denote (table brMs (k + 2)) BlockReturnSearch.«bounded».body c
      { st with env := BlockReturnSearch.«bounded».params.zip [.int x, .int cap] } =
      (.ok (.int (if cap < x then cap else x * 2 + 1)), st2) := by
    rw [BlockReturnSearch.Code.«bounded_eq»]
    simp only [BlockReturnSearch.Code.«bounded», RubyM.bind_run, var_run]
    have hmk : procM false ["y"] ["cap"] bBody c
        { st with env := BlockReturnSearch.«bounded».params.zip [.int x, .int cap] } = (.ok pv, st2) := by
      simp [procM, procLitO, ensureCells, ensureCell, procEnv, allocO, BlockReturnSearch.«bounded», Env.lookup, Env.set,
        List.lookup, selfKey, ctorKey, st2, pv, H, h, bHeap]
    simp only [show Env.lookup (BlockReturnSearch.«bounded».params.zip [Value.int x, .int cap]) "x" = .int x from rfl, bindO_ok]
    rw [show (procM false ["y"] ["cap"] (.seq (.ite (.binop .gt (.var "y") (.cvar "cap")) (.brk (.cvar "cap")) .nil)
      (.binop .mul (.var "y") (.int 2)))) = procM false ["y"] ["cap"] bBody from rfl, hmk, bindO_ok, callProcM_run, hap]
    by_cases hx : cap < x
    · simp only [hx, ite_true]
      rw [homeO_brkProc]
    · simp only [hx, ite_false]
      rw [homeO_ok]
  rw [table_call rfl rfl hbody]

/-! ## Integer の桁数つきの丸め（`round_gap`） -/

/-- **`round_gap(n)`**: `n.ceil(-2) - n.floor(-2)` は、n が 100 の倍数なら 0、そうでなければ 100 を返し、状態を変えない
（両モード。Spinel モードでは、100 の倍数に切り上げた値と切り捨てた値が int64 に収まること）。 -/
theorem round_gap_call (k : Nat) (c : Ctx) (st : St) (n : Int)
    (hc : Fits c.mode (intCeilPow10 n 2)) (hf : Fits c.mode (intFloorPow10 n 2)) :
    table brMs (k + 1) "round_gap" [.int n] c st = (.ok (.int (if n % 100 = 0 then 0 else 100)), st) := by
  have hm2 : Fits c.mode (-2) := fits_of_le (by decide) (by decide)
  have hsub : Fits c.mode (intCeilPow10 n 2 - intFloorPow10 n 2) := by
    rw [ceil_sub_floor_two]; split <;> exact fits_of_le (by decide) (by decide)
  have hce : intRoundN c.mode .ceil n (-2) = .ok (.int (intCeilPow10 n 2)) :=
    intRoundN_neg (r := .ceil) (k := 2) (by decide) (by decide) hc
  have hfl : intRoundN c.mode .floor n (-2) = .ok (.int (intFloorPow10 n 2)) :=
    intRoundN_neg (r := .floor) (k := 2) (by decide) (by decide) hf
  refine table_call_pure { st with env := [("n", .int n)] } (m := BlockReturnSearch.«round_gap») rfl rfl ?_ rfl
  rw [BlockReturnSearch.Code.«round_gap_eq»]
  simp [rubym, BlockReturnSearch.Code.«round_gap», BlockReturnSearch.«round_gap», Env.lookup_cons, lit_run hm2,
    dispatch_int, evalSend, hce, hfl, liftE, evalBinOp_sub hsub, ceil_sub_floor_two]

end SpinelSem.Specs.BlockReturnSearch
