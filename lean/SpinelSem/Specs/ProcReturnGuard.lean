import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ProcReturnGuard
import SpinelSem.ProcReturnLemmas

/-!
# tests/programs/proc_return_guard.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ProcReturnGuard.Code.<メソッド名>`）と、
それが評価器と一致すること（`ProcReturnGuard.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ProcReturnGuard.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ProcReturnGuard

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/proc_return_guard.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ProcReturnGuard.program =
      { stdout := "7\n-1\n-1\n5\n-1\nbefore\n", error := some (.exc "LocalJumpError" "unexpected return") } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false
open SpinelSem SpinelSem.FromRuby

/-!
### BalasRuby 段階16: 作ったメソッドが動いている間の proc の `return` の定理

`tests/programs/proc_return_guard.rb` を Ruby のまま書き、仕様をここで証明する（docs/decisions/2026-12-01-proc-return-home.md）。

- `checked_sum_call`: **proc の `return` で作ったメソッドから戻る**。`check = proc { |x| return -1 if x < 0 }` を2回呼び、
  どちらかが負なら `check` の中の `return -1` で `checked_sum` が -1 を返す。そうでなければ `a + b`
- `first_square_at_least_spec`: **別のメソッドに渡した proc の `return`**。`found` を `run_check` に渡して呼ばせ、
  `found` の中の `return x` が `run_check` を通り抜けて `first_square_at_least` の値になる。x² ≥ t になる最初の x、なければ -1
- `program_output`: ファイル全体の出力（両モード）。最後に、`make_guard` が返した proc を呼ぶと、
  作った呼び出しが終わっているので LocalJumpError で止まる
-/

/-- proc_return_guard.rb のメソッド表（トップレベルの `def` は、後に書いたものが先頭）。 -/
def prMs : Methods := [ProcReturnGuard.«make_guard», ProcReturnGuard.«first_square_at_least», ProcReturnGuard.«run_check»,
  ProcReturnGuard.«checked_sum»]

theorem pr_call_find : prMs.find? procCallName = none := rfl
theorem pr_call_bt : blockTarget? prMs procCallName = none := rfl
theorem pr_call_pt : procArgTarget? prMs procCallName = none := rfl

/-! ## proc の `return` で作ったメソッドから戻る（`checked_sum`） -/

/-- `checked_sum` の `check` の本体 `return -1 if x < 0`。 -/
def csBody : Expr := .ite (.binop .lt (.var "x") (.int 0)) (.ret (.int (-1))) .nil

/-- `checked_sum` がヒープに足すもの（番地 `h` から）: 呼び出しの印と、`check` の Proc（環境は印だけ）。 -/
def csHeap (h : Nat) : Heap := [.home, .proc false ["x"] csBody [(homeKey, .ref homeClass h)]]

/-- `check.call(x)`: x が負なら、作った呼び出し（印 `h`）への `return -1`（`retHome`）で止まり、そうでなければ nil。 -/
theorem check_call (k h : Nat) (c : Ctx) (s : St) (x : Int)
    (hp : s.heap[h + 1]? = some (.proc false ["x"] csBody [(homeKey, .ref homeClass h)])) :
    table prMs (k + 1) procCallName [.ref "Proc" (h + 1), .int x] c s =
      if x < 0 then (.error (.retHome h (.int (-1))), { s with env := [("x", .int x), (homeKey, .ref homeClass h)] })
      else (.ok .nil, { s with env := s.env, frames := s.frames }) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hm1 : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
  have hbp : bindParams [(homeKey, .ref homeClass h)] ["x"] (yieldArgs ["x"] [.int x] s.heap) =
      [("x", .int x), (homeKey, .ref homeClass h)] := by
    simp [bindParams, yieldArgs, Env.set]
  by_cases hx : x < 0
  · have hb : denote (table prMs k) csBody c
        { s with env := bindParams [(homeKey, .ref homeClass h)] ["x"] (yieldArgs ["x"] [.int x] s.heap) } =
        (.error (.ret (.int (-1))), { s with env := [("x", .int x), (homeKey, .ref homeClass h)] }) := by
      rw [hbp]
      simp [csBody, denote, rubym, Env.lookup_cons, lit_run hc0, lit_run hm1, evalBinOp_lt, hx, returnM_run]
    rw [ite_eq_left hx, table_proc_call_ret pr_call_find pr_call_bt pr_call_pt hp hb, procRetErr_home]
  · have hb : denote (table prMs k) csBody c
        { s with env := bindParams [(homeKey, .ref homeClass h)] ["x"] (yieldArgs ["x"] [.int x] s.heap) } =
        (.ok .nil, { s with env := [("x", .int x), (homeKey, .ref homeClass h)] }) := by
      rw [hbp]
      simp [csBody, denote, rubym, Env.lookup_cons, lit_run hc0, evalBinOp_lt, hx]
    rw [ite_eq_right hx, table_proc_call pr_call_find pr_call_bt pr_call_pt hp hb]

/-- **proc の `return` で作ったメソッドから戻る**: `checked_sum(a, b)` は、a か b が負なら `check` の中の `return -1` で -1 を返し、
そうでなければ `a + b` を返す。ヒープの末尾に呼び出しの印と `check` の Proc を置き、出力とローカル変数は変えない。
a と b が負でないときは `a + b` が Integer の範囲に収まること。 -/
theorem checked_sum_call (k : Nat) (c : Ctx) (st : St) (a b : Int) (hfit : 0 ≤ a → 0 ≤ b → Fits c.mode (a + b)) :
    table prMs (k + 2) "checked_sum" [.int a, .int b] c st =
      (.ok (.int (if a < 0 ∨ b < 0 then -1 else a + b)), { st with heap := st.heap ++ csHeap st.heap.length }) := by
  let h := st.heap.length
  let H : Heap := st.heap ++ csHeap h
  let pv : Value := .ref "Proc" (h + 1)
  have hproc : H[h + 1]? = some (.proc false ["x"] csBody [(homeKey, .ref homeClass h)]) := by
    simp [H, h, csHeap, List.getElem?_append_right]
  let E1 : Env := [("check", pv), (homeKey, .ref homeClass h), ("a", .int a), ("b", .int b)]
  let st1 : St := { st with env := E1, heap := H }
  have hmk : procM false ["x"] [] csBody c
      { st with env := (homeKey, .ref homeClass h) :: ["a", "b"].zip [.int a, .int b], heap := st.heap ++ [.home] } =
      (.ok pv, { st with env := (homeKey, .ref homeClass h) :: ["a", "b"].zip [.int a, .int b], heap := H }) := by
    simp [procM, procLitO, ensureCells, procEnv, allocO, List.lookup, selfKey, ctorKey, pv, H, h, csHeap]
  have hcall : ∀ (s : St) x, s.heap = H → dispatch (table prMs (k + 1)) pv "call" [.int x] c s =
      if x < 0 then (.error (.retHome h (.int (-1))), { s with env := [("x", .int x), (homeKey, .ref homeClass h)] })
      else (.ok .nil, s) := fun s x hs => by
    rw [show pv = .ref "Proc" (h + 1) from rfl, dispatch_proc, check_call k h c s x (hs ▸ hproc)]
  have hb : denote (table prMs (k + 1)) ProcReturnGuard.«checked_sum».body c
      { st with env := (homeKey, .ref homeClass st.heap.length) :: ProcReturnGuard.«checked_sum».params.zip [.int a, .int b],
                heap := st.heap ++ [.home] } =
      if a < 0 then (.error (.retHome h (.int (-1))), { st1 with env := [("x", .int a), (homeKey, .ref homeClass h)] })
      else if b < 0 then (.error (.retHome h (.int (-1))), { st1 with env := [("x", .int b), (homeKey, .ref homeClass h)] })
      else (.ok (.int (a + b)), st1) := by
    rw [ProcReturnGuard.Code.«checked_sum_eq»]
    simp only [ProcReturnGuard.Code.«checked_sum», RubyM.bind_run]
    rw [show ProcReturnGuard.«checked_sum».params = ["a", "b"] from rfl,
      show (.ite (.binop .lt (.var "x") (.int 0)) (.ret (.int (-1))) .nil : Expr) = csBody from rfl, hmk]
    by_cases ha : a < 0
    · simp [ha, assign_run, var_run, Env.set, Env.lookup_cons, hcall, st1, E1]
    · by_cases hb : b < 0
      · simp [ha, hb, assign_run, var_run, Env.set, Env.lookup_cons, hcall, st1, E1]
      · simp [ha, hb, assign_run, var_run, Env.set, Env.lookup_cons, hcall, st1, E1, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int,
          evalBinOp_add (hfit (by omega) (by omega)), liftE_ok]
  by_cases ha : a < 0
  · rw [ite_eq_left ha] at hb
    rw [table_call_home_retHome rfl rfl (by decide) hb]
    simp [ha, st1, H, h]
  · by_cases hb' : b < 0
    · rw [ite_eq_right ha, ite_eq_left hb'] at hb
      rw [table_call_home_retHome rfl rfl (by decide) hb]
      simp [ha, hb', st1, H, h]
    · rw [ite_eq_right ha, ite_eq_right hb'] at hb
      rw [table_call_home_ok rfl rfl (by decide) hb]
      simp [ha, hb', st1, H, h]

/-! ## 別のメソッドに渡した proc の `return`（`first_square_at_least`） -/

/-- `first_square_at_least` の `found` の本体 `return x if x * x >= t`（`t` はとらえた変数）。 -/
def fsBody : Expr :=
  .ite (.binop .ge (.binop .mul (.var "x") (.var "x")) (.cvar "t")) (.ret (.var "x")) .nil

/-- `found` の環境（呼び出しの印 `h` と、`t` のセル `h + 1`）。 -/
def fsEnv (h : Nat) : Env := [(homeKey, .ref homeClass h), ("t", .ref "%cell" (h + 1))]

/-- `first_square_at_least` がヒープに足すもの（番地 `h` から）: 呼び出しの印、`t` のセル、`found` の Proc。 -/
def fsHeap (h : Nat) (t : Int) : Heap := [.home, .cell (.int t), .proc false ["x"] fsBody (fsEnv h)]

/-- `found.call(i)`: `t ≤ i²` なら、作った呼び出し（印 `h`）への `return i`（`retHome`）で止まり、そうでなければ nil。 -/
theorem found_call (k h : Nat) (c : Ctx) (s : St) (t : Int) (i : Nat) (hsq : Fits c.mode ((i : Int) * i))
    (hcell : s.heap[h + 1]? = some (.cell (.int t))) (hp : s.heap[h + 2]? = some (.proc false ["x"] fsBody (fsEnv h))) :
    table prMs (k + 1) procCallName [.ref "Proc" (h + 2), .int i] c s =
      if t ≤ (i : Int) * i then (.error (.retHome h (.int i)), { s with env := ("x", .int i) :: fsEnv h })
      else (.ok .nil, s) := by
  have hbp : bindParams (fsEnv h) ["x"] (yieldArgs ["x"] [.int i] s.heap) = ("x", .int i) :: fsEnv h := by
    simp [bindParams, yieldArgs, Env.set, fsEnv]
  have hcr : cellRead s.heap (.ref "%cell" (h + 1)) = .int t := cellRead_cell hcell
  by_cases hx : t ≤ (i : Int) * i
  · have hb : denote (table prMs k) fsBody c { s with env := bindParams (fsEnv h) ["x"] (yieldArgs ["x"] [.int i] s.heap) } =
        (.error (.ret (.int i)), { s with env := ("x", .int i) :: fsEnv h }) := by
      rw [hbp]
      simp [fsBody, fsEnv, denote, rubym, cvar_run, Env.lookup_cons, hcr, evalBinOp_mul hsq, evalBinOp_ge, hx, returnM_run]
    rw [ite_eq_left hx, table_proc_call_ret pr_call_find pr_call_bt pr_call_pt hp hb]
    simp [fsEnv, procRetErr, List.lookup]
  · have hb : denote (table prMs k) fsBody c { s with env := bindParams (fsEnv h) ["x"] (yieldArgs ["x"] [.int i] s.heap) } =
        (.ok .nil, { s with env := ("x", .int i) :: fsEnv h }) := by
      rw [hbp]
      simp [fsBody, fsEnv, denote, rubym, cvar_run, Env.lookup_cons, hcr, evalBinOp_mul hsq, evalBinOp_ge, hx]
    rw [ite_eq_right hx, table_proc_call pr_call_find pr_call_bt pr_call_pt hp hb]

/-- `run_check(found, i)`: `found` の `return i` は `run_check` を通り抜ける（`retHome` のまま止まる）。そうでなければ 0。 -/
theorem run_check_found (k h : Nat) (c : Ctx) (s : St) (t : Int) (i : Nat) (hsq : Fits c.mode ((i : Int) * i))
    (hcell : s.heap[h + 1]? = some (.cell (.int t))) (hp : s.heap[h + 2]? = some (.proc false ["x"] fsBody (fsEnv h))) :
    table prMs (k + 2) "run_check" [.ref "Proc" (h + 2), .int i] c s =
      if t ≤ (i : Int) * i then (.error (.retHome h (.int i)), { s with env := ("x", .int i) :: fsEnv h })
      else (.ok (.int 0), s) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let s1 : St := { s with env := [("f", .ref "Proc" (h + 2)), ("x", .int i)] }
  have hfc := found_call k h c s1 t i hsq hcell hp
  have hb : denote (table prMs (k + 1)) ProcReturnGuard.«run_check».body c s1 =
      if t ≤ (i : Int) * i then (.error (.retHome h (.int i)), { s with env := ("x", .int i) :: fsEnv h })
      else (.ok (.int 0), s1) := by
    rw [ProcReturnGuard.Code.«run_check_eq»]
    simp only [ProcReturnGuard.Code.«run_check», RubyM.bind_run, var_run]
    rw [show s1.env.lookup "f" = .ref "Proc" (h + 2) from rfl, bindO_ok, show s1.env.lookup "x" = .int i from rfl,
      bindO_ok, dispatch_proc, hfc]
    by_cases hx : t ≤ (i : Int) * i
    · simp [hx, s1]
    · simp [hx, lit_run hc0]
  by_cases hx : t ≤ (i : Int) * i
  · rw [ite_eq_left hx] at hb ⊢
    exact table_call_error rfl rfl hb (retHome_ne_ret _ _)
  · rw [ite_eq_right hx] at hb ⊢
    rw [table_call rfl rfl hb]

/-- **別のメソッドに渡した proc の `return`**（共通の形）: `i < j` では `i² < t`、`j < n` なら `t ≤ j²` のとき、
`first_square_at_least(n, t)` は `j < n` なら `j`（`found` の中の `return j` が `run_check` を通り抜けて戻る）、
そうでなければ -1 を返す。ヒープの末尾に呼び出しの印・`t` のセル・`found` の Proc を置き、出力とローカル変数は変えない。
繰り返しの上限は `n` より大きく、`n` と `n²` が Integer の範囲に収まること。 -/
theorem first_square_at_least_spec (k : Nat) (c : Ctx) (st : St) (n : Nat) (t : Int) (j : Nat) (hj : j ≤ n)
    (hpre : ∀ i, i < j → (i : Int) * i < t) (hat : j < n → t ≤ (j : Int) * j)
    (hfuel : n < c.fuel) (hn : Fits c.mode n) (hsq : Fits c.mode ((n : Int) * n)) :
    table prMs (k + 3) "first_square_at_least" [.int n, .int t] c st =
      (.ok (.int (if j < n then j else -1)), { st with heap := st.heap ++ fsHeap st.heap.length t }) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hm1 : Fits c.mode (-1) := fits_of_le (by decide) (by decide)
  have hfit : ∀ i, i < n → Fits c.mode ((i : Int) + 1) := fun i hi => by
    have := fits_nat_le hn (x := i + 1) (by omega)
    simpa using this
  have hsqi : ∀ i, i < n → Fits c.mode ((i : Int) * i) := fun i hi => by
    have h1 : (i : Int) * i ≤ (n : Int) * n := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have h0 : 0 ≤ (i : Int) * i := Int.mul_nonneg (by omega) (by omega)
    rcases hsq with h | ⟨_, h2⟩
    · exact .inl h
    · exact .inr ⟨by simp only [int64Min]; omega, by omega⟩
  let h := st.heap.length
  let H : Heap := st.heap ++ fsHeap h t
  let pv : Value := .ref "Proc" (h + 2)
  have hcell : H[h + 1]? = some (.cell (.int t)) := by
    simp [H, h, fsHeap, List.getElem?_append_right]
  have hproc : H[h + 2]? = some (.proc false ["x"] fsBody (fsEnv h)) := by
    simp [H, h, fsHeap, List.getElem?_append_right]
  let LE : Nat → Env := fun i =>
    [("i", .int i), ("found", pv), ("t", .ref "%cell" (h + 1)), (homeKey, .ref homeClass h), ("n", .int n)]
  -- 繰り返しの結果についての性質
  let Q : Outcome Value → Prop := fun r =>
    (j = n → ∃ s', r = (.ok .nil, s') ∧ s'.heap = H ∧ s'.out = st.out) ∧
    (j < n → ∃ s', r = (.error (.retHome h (.int j)), s') ∧ s'.heap = H ∧ s'.out = st.out)
  let P : St → Prop := fun s => ∃ i, i ≤ j ∧ s.env = LE i ∧ s.heap = H ∧ s.out = st.out
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int m => (n - m).toNat
    | _ => 0
  let s0 : St := { st with env := LE 0, heap := H }
  have hW : Q (whileM (do binop .lt (← var "i") (← var "n"))
      (do let _ ← table prMs (k + 2) "run_check" [← var "found", ← var "i"]
          assign "i" (← binop .add (← var "i") (← lit 1))) c s0) := by
    refine whileM_of_inv' P Q μ ?step ⟨0, by omega, rfl, rfl, rfl⟩ ?μ0
    case μ0 => simp [μ, s0, LE, Env.lookup_cons]; omega
    case step =>
      rintro s ⟨i, hi, hse, hsh, hso⟩
      have hli : s.env.lookup "i" = .int i := by simp [hse, LE, Env.lookup_cons]
      have hln : s.env.lookup "n" = .int n := by simp [hse, LE, Env.lookup_cons]
      have hlf : s.env.lookup "found" = pv := by simp [hse, LE, Env.lookup_cons]
      refine ⟨.bool (decide ((i : Int) < n)), s, ?_, ?_, ?_⟩
      · simp [rubym, hli, hln, evalBinOp_lt]
      · intro hc
        simp only [truthy_bool, decide_eq_true_eq] at hc
        have hlt : i < n := by exact_mod_cast hc
        have hrc : table prMs (k + 2) "run_check" [pv, .int i] c s = _ :=
          run_check_found k h c s t i (hsqi i hlt) (hsh ▸ hcell) (hsh ▸ hproc)
        rcases Nat.lt_or_ge i j with hij | hij
        · left
          have hnx : ¬ t ≤ (i : Int) * i := by have := hpre i hij; omega
          rw [ite_eq_right hnx] at hrc
          refine ⟨.int ((i : Int) + 1), { s with env := LE (i + 1) }, ?_, ⟨i + 1, hij, rfl, hsh, hso⟩, ?_⟩
          · simp only [RubyM.bind_run, var_run, hlf, hli, bindO_ok, hrc, lit_run hc1, binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int,
              evalBinOp_add (hfit i hlt), liftE_ok, assign_run]
            simp [hse, LE, Env.set]
          · simp [μ, hse, LE, Env.lookup_cons]; omega
        · right
          have hij' : i = j := by omega
          subst hij'
          have hx : t ≤ (i : Int) * i := hat (by omega)
          rw [ite_eq_left hx] at hrc
          refine ⟨_, { s with env := ("x", .int i) :: fsEnv h }, ?_, retHome_ne_next _ _, retHome_ne_brk _ _,
            fun h => absurd h (by omega), fun _ => ⟨_, rfl, hsh, hso⟩⟩
          simp only [RubyM.bind_run, var_run, hlf, hli, bindO_ok, hrc, bindO_error]
      · intro hc
        simp only [truthy_bool, decide_eq_false_iff_not] at hc
        have hi' : i = n := by omega
        subst hi'
        have hjn : j = i := by omega
        subst hjn
        exact ⟨fun _ => ⟨s, rfl, hsh, hso⟩, fun h => absurd h (by omega)⟩
  -- 本体の始め: found を作って i = 0
  have hstart : ∀ r, whileM (do binop .lt (← var "i") (← var "n"))
      (do let _ ← table prMs (k + 2) "run_check" [← var "found", ← var "i"]
          assign "i" (← binop .add (← var "i") (← lit 1))) c s0 = r →
      denote (table prMs (k + 2)) ProcReturnGuard.«first_square_at_least».body c
        { st with env := (homeKey, .ref homeClass st.heap.length) ::
            ProcReturnGuard.«first_square_at_least».params.zip [.int n, .int t], heap := st.heap ++ [.home] } =
        bindO r (fun _ st' => lit (-1) c st') := by
    intro r hr
    rw [ProcReturnGuard.Code.«first_square_at_least_eq»]
    simp only [ProcReturnGuard.Code.«first_square_at_least», RubyM.bind_run]
    rw [show (.ite (.binop .ge (.binop .mul (.var "x") (.var "x")) (.cvar "t")) (.ret (.var "x")) .nil : Expr) = fsBody
      from rfl]
    have hmk : procM false ["x"] ["t"] fsBody c
        { st with env := (homeKey, .ref homeClass st.heap.length) ::
            ProcReturnGuard.«first_square_at_least».params.zip [.int n, .int t], heap := st.heap ++ [.home] } =
        (.ok pv, { st with env := [("t", .ref "%cell" (h + 1)), (homeKey, .ref homeClass h), ("n", .int n)], heap := H }) := by
      simp [procM, procLitO, ensureCells, ensureCell, procEnv, allocO, List.lookup, Env.lookup, Env.set, selfKey, ctorKey,
        ProcReturnGuard.«first_square_at_least», pv, H, h, fsHeap, fsEnv]
    simp only [hmk, bindO_ok, assign_run, lit_run hc0]
    rw [← hr]
    congr 1
  have hfin : ∀ s', s'.heap = H → s'.out = st.out →
      ({ (bindO (Except.ok Value.nil, s') (fun _ st' => lit (-1) c st')).2 with env := st.env, frames := st.frames } : St) =
        { st with heap := st.heap ++ fsHeap st.heap.length t } := by
    intro s' hh ho
    simp [lit_run hm1, hh, ho, H, h]
  obtain ⟨hQn, hQs⟩ := hW
  by_cases hjn : j < n
  · obtain ⟨s', hw, hsh, hso⟩ := hQs hjn
    have hb := hstart _ hw
    rw [bindO_error] at hb
    rw [table_call_home_retHome rfl rfl (by decide) hb, ite_eq_left hjn]
    simp [hsh, hso, H, h]
  · obtain ⟨s', hw, hsh, hso⟩ := hQn (by omega)
    have hb := hstart _ hw
    rw [bindO_ok, lit_run hm1] at hb
    rw [table_call_home_ok rfl rfl (by decide) hb, ite_eq_right hjn]
    simp [hsh, hso, H, h]

/-- `first_square_at_least` で見つかる場合: `j < n` が `j² ≥ t` になる最初の数なら、`j` を返す。 -/
theorem first_square_at_least_found (k : Nat) (c : Ctx) (st : St) (n : Nat) (t : Int) (j : Nat) (hj : j < n)
    (hat : t ≤ (j : Int) * j) (hpre : ∀ i, i < j → (i : Int) * i < t)
    (hfuel : n < c.fuel) (hn : Fits c.mode n) (hsq : Fits c.mode ((n : Int) * n)) :
    table prMs (k + 3) "first_square_at_least" [.int n, .int t] c st =
      (.ok (.int j), { st with heap := st.heap ++ fsHeap st.heap.length t }) := by
  rw [first_square_at_least_spec k c st n t j (by omega) hpre (fun _ => hat) hfuel hn hsq, ite_eq_left hj]

/-- `first_square_at_least` で見つからない場合: `n` より小さいどの数も `x² < t` なら、-1 を返す。 -/
theorem first_square_at_least_missing (k : Nat) (c : Ctx) (st : St) (n : Nat) (t : Int)
    (hnone : ∀ i, i < n → (i : Int) * i < t)
    (hfuel : n < c.fuel) (hn : Fits c.mode n) (hsq : Fits c.mode ((n : Int) * n)) :
    table prMs (k + 3) "first_square_at_least" [.int n, .int t] c st =
      (.ok (.int (-1)), { st with heap := st.heap ++ fsHeap st.heap.length t }) := by
  rw [first_square_at_least_spec k c st n t n (Nat.le_refl _) hnone (fun h => absurd h (Nat.lt_irrefl _)) hfuel hn hsq,
    ite_eq_right (Nat.lt_irrefl _)]

end SpinelSem.Specs.ProcReturnGuard
