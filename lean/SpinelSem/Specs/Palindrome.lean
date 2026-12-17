import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Palindrome
import SpinelSem.StringLemmas
import SpinelSem.StrUtf8Lemmas

/-!
# tests/programs/palindrome.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Palindrome.Code.<メソッド名>`）と、
それが評価器と一致すること（`Palindrome.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Palindrome.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Palindrome

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/palindrome.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Palindrome.program =
      { stdout := "ybuRsalaB\n\ntrue\nfalse\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-!
### String を使う Ruby のプログラムの定理

`tests/programs/fizzbuzz.rb`、`digits_str.rb`、`palindrome.rb` を Ruby のまま書き、仕様をここで証明する。
流れは`Specs/Fib.lean・Specs/Gcd.lean・Specs/EvenOdd.lean・Specs/Prime.lean・Specs/Collatz.lean`と同じで、翻訳した Lean のコード（`FromRuby/*.lean` の `Code.«m»`）について
仕様を示し、一般の定理（`runDenote_correct`）で意味論（`runProgram`）の言葉にする。
計算には simp の集合 `rubym`（`SimpAttr.lean`）を使う。
-/

/-! ## palindrome.rb（String#[] と length と while で文字列を逆にする） -/

/-- 小さい整数はどのモードでも範囲に収まる（`fits_of_le` の言い換え）。 -/
theorem fits_small {m : IntMode} {z : Int} (h0 : -1 ≤ z) (h1 : z ≤ 9223372036854775807) : Fits m z :=
  fits_of_le (by simp [int64Min]; omega) h1

/-- `reverse(s)` の本体は、s の文字を逆に並べた文字列を返し、出力しない。while の上限は s の長さより大きいこと。 -/
theorem reverse_body (s : String) (c : Ctx) (hm : c.mode = .cruby ∨ s.length ≤ 9223372036854775807)
    (hfuel : s.length < c.fuel) (call : Callee) (st : St) :
    ∃ st', Palindrome.Code.«reverse» call c { st with env := [("s", .str s)] } =
      (.ok (.str (String.ofList s.toList.reverse)), st') ∧ (st'.out, st'.heap) = (st.out, st.heap) := by
  have hlen : s.toList.length = s.length := String.length_toList
  have hfitz : ∀ z : Int, -1 ≤ z → z ≤ s.length → Fits c.mode z := fun z h0 h1 => by
    rcases hm with h | h
    · exact .inl h
    · exact fits_small h0 (by omega)
  have hsub : Fits c.mode ((s.length : Int) - 1) := hfitz _ (by omega) (by omega)
  simp only [Palindrome.Code.«reverse», RubyM.bind_run, bindO_ok, strLit_run (by decide : isAscii "" = true),
    assign_run, var_run, dispatch_str, reduceStrArrNames, reduceReHashArgs, reduceStrLitEq, reduceIsBuiltinMethod, evalSend_length, liftE_ok, lit_run (fits_small (by omega) (by omega) : Fits c.mode 1),
    binop_r_int, strDeref_int, strDeref_str, strDeref_nil, strDeref_bool, strDeref_float, strDeref_sym, evalBinOp_sub hsub, Env.lookup_set_of_ne _ _ (show "s" ≠ "r" by decide), Env.lookup_cons, ite_true]
  generalize hW : whileM _ _ c _ = W
  let cs := s.toList
  have hcs : cs.length = s.length := hlen
  let P : St → Prop := fun t => (t.out, t.heap) = (st.out, st.heap) ∧ t.env.lookup "s" = .str s ∧
    ∃ j : Int, -1 ≤ j ∧ j < cs.length ∧ t.env.lookup "i" = .int j ∧
      ∃ x : String, t.env.lookup "r" = .str x ∧ x.toList = (cs.drop (j + 1).toNat).reverse
  let Q : St → Prop := fun t => (t.out, t.heap) = (st.out, st.heap) ∧
    ∃ x : String, t.env.lookup "r" = .str x ∧ x.toList = cs.reverse
  let μ : St → Nat := fun t => match t.env.lookup "i" with
    | .int j => (j + 1).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨rfl, by simp [rubym], (s.length : Int) - 1, by omega, by omega, by simp [rubym], "", by simp [rubym], ?_⟩
    have : ((s.length : Int) - 1 + 1).toNat = cs.length := by simp [cs, hlen]
    rw [this, List.drop_length]; rfl
  case μ0 => simp only [μ, Env.lookup_set_self]; omega
  case step =>
    clear hW
    rintro t ⟨hout, hs, j, hj1, hjn, hi, x, hr, hx⟩
    refine ⟨.bool (decide (j ≥ 0)), t, by simp [rubym, hi], ?_, ?_⟩
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      obtain ⟨jn, rfl⟩ : ∃ jn : Nat, j = jn := ⟨j.toNat, by omega⟩
      have hjn' : jn < cs.length := by omega
      have hidx := strIndex_of_lt s jn hjn'
      refine ⟨.int ((jn : Int) - 1),
        { t with env := (t.env.set "r" (.str (x ++ String.singleton cs[jn]))).set "i" (.int ((jn : Int) - 1)) },
        ?_, ?_, ?_⟩
      · simp [rubym, hi, hr, hs, hidx, evalBinOp_sub (hfitz ((jn : Int) - 1) (by omega) (by omega)), cs]
      · refine ⟨hout, by simp [rubym, hs], (jn : Int) - 1, by omega, by omega, by simp [rubym],
          x ++ String.singleton cs[jn], by simp [rubym], ?_⟩
        rw [String.toList_append, String.toList_singleton, hx,
          show ((jn : Int) - 1 + 1).toNat = jn by omega, show ((jn : Int) + 1).toNat = jn + 1 by omega]
        conv => rhs; rw [List.drop_eq_getElem_cons hjn']
        rw [List.reverse_cons]
      · simp only [μ, hi, Env.lookup_set_self]; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not] at hc
      have : j = -1 := by omega
      subst this
      exact ⟨hout, x, hr, by simpa using hx⟩
  obtain ⟨t, rfl, hout, x, hr, hx⟩ := hres
  refine ⟨t, ?_, hout⟩
  simp only [bindO_ok, hr]
  congr
  apply String.ext
  simp [hx, cs]

/-- 文字列を逆にした文字列（仕様）。 -/
def revStr (s : String) : String := String.ofList s.toList.reverse

/-- palindrome.rb のメソッド表（後に定義したものが先頭）。 -/
def palMethods : Methods := [Palindrome.«palindrome?», Palindrome.«reverse»]

/-- `reverse(s)` の呼び出しは `revStr s` を返し、状態を変えない。 -/
theorem reverse_call (s : String) (k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ s.length ≤ 9223372036854775807)
    (hfuel : s.length < c.fuel) (st : St) :
    table palMethods (k + 1) "reverse" [.str s] c st = (.ok (.str (revStr s)), st) := by
  obtain ⟨st', h, hout⟩ := reverse_body s c hm hfuel (table palMethods k) st
  refine table_call_pure st' (m := Palindrome.«reverse») rfl rfl ?_ (congrArg Prod.fst hout) (congrArg Prod.snd hout)
  rw [Palindrome.Code.«reverse_eq»]
  exact h

/-- `palindrome?(s)` の呼び出しは「s を逆にしても同じか」を返し、状態を変えない。 -/
theorem palindrome_call (s : String) (k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ s.length ≤ 9223372036854775807)
    (hfuel : s.length < c.fuel) (st : St) :
    table palMethods (k + 2) "palindrome?" [.str s] c st = (.ok (.bool (decide (s.toList.reverse = s.toList))), st) := by
  have hp : Palindrome.«palindrome?».params = ["s"] := rfl
  refine table_call_pure { st with env := [("s", .str s)] } (m := Palindrome.«palindrome?») rfl rfl ?_ rfl
  rw [Palindrome.Code.«palindrome?_eq»]
  have hr := reverse_call s k c hm hfuel { st with env := [("s", .str s)] }
  simp only [Palindrome.Code.«palindrome?», hp, RubyM.bind_run, var_run, List.zip_cons_cons, List.zip_nil_left,
    Env.lookup_cons, ite_true, bindO_ok, hr, binop_str, strDeref_int, strDeref_str, strDeref_nil, strDeref_bool, strDeref_float, strDeref_sym, evalBinOp_eq_str, liftE_ok]
  congr 3
  apply decide_eq_decide.mpr
  constructor
  · intro h
    have h' := congrArg String.toList h
    simp only [revStr, String.toList_ofList] at h'
    exact h'.symm
  · intro h; apply String.ext; simp [revStr, h]

/-- **palindrome.rb の `palindrome?(s)` は、s を逆にしても同じなら `true`、違えば `false` を出力する**
（s は UTF-8 の文字列で、ASCII でなくてよい。文字を単位に比べる。Spinel モードでは長さが int64 に収まる）。
docs/decisions/2026-12-17-utf8-strings.md で `palindrome_rb` から ASCII の前提を外したもの。 -/
theorem palindrome_rb_utf8 (m : IntMode) (s : String)
    (hm : m = .cruby ∨ s.length ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callsProgramE [Palindrome.«reverse», Palindrome.«palindrome?»] [("palindrome?", [.str s])]) =
        { stdout := if s.toList.reverse = s.toList then "true\n" else "false\n", error := none } := by
  have h := callsProgramE_correct m [Palindrome.«reverse», Palindrome.«palindrome?»] [("palindrome?", [.str s])]
    [.bool (decide (s.toList.reverse = s.toList))]
    ⟨s.length + 2, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      exact .cons ⟨[.str s], fun call st => denoteArgs_str_utf8 s call _ st,
        fun st => palindrome_call s k' { mode := m, fuel := k' + 2 } hm (by simp; omega) st⟩ .nil⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  by_cases hp : s.toList.reverse = s.toList <;> simp [expectedLines, Value.toS, hp]

/-- **palindrome.rb の `palindrome?(s)` は、s を逆にしても同じなら `true`、違えば `false` を出力する**
（s は ASCII の文字列。Spinel モードでは長さが int64 に収まる）。`palindrome_rb_utf8` の系。 -/
theorem palindrome_rb (m : IntMode) (s : String) (_hs : isAscii s = true)
    (hm : m = .cruby ∨ s.length ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callsProgramE [Palindrome.«reverse», Palindrome.«palindrome?»] [("palindrome?", [.str s])]) =
        { stdout := if s.toList.reverse = s.toList then "true\n" else "false\n", error := none } :=
  palindrome_rb_utf8 m s hm

/-- **palindrome.rb の `reverse(s)` は、s の文字を逆に並べた文字列を出力する**
（s は改行で始まらない UTF-8 の文字列で、ASCII でなくてよい。改行で始まると、逆にした文字列が改行で終わり、`puts` が改行を足さない）。
docs/decisions/2026-12-17-utf8-strings.md で `reverse_rb` から ASCII の前提を外したもの。 -/
theorem reverse_rb_utf8 (m : IntMode) (s : String) (hn : s.toList.head? ≠ some '\n')
    (hm : m = .cruby ∨ s.length ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callsProgramE [Palindrome.«reverse», Palindrome.«palindrome?»] [("reverse", [.str s])]) =
        { stdout := revStr s ++ "\n", error := none } := by
  have h := callsProgramE_correct m [Palindrome.«reverse», Palindrome.«palindrome?»] [("reverse", [.str s])]
    [.str (revStr s)]
    ⟨s.length + 2, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact .cons ⟨[.str s], fun call st => denoteArgs_str_utf8 s call _ st,
        fun st => reverse_call s k' { mode := m, fuel := k' + 1 } hm (by simp; omega) st⟩ .nil⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  have hl : (Value.str (revStr s)).putsLine = revStr s := by
    apply putsLine_str
    simpa [revStr, List.getLast?_reverse] using hn
  simp [expectedLines, hl]

/-- **palindrome.rb の `reverse(s)` は、s の文字を逆に並べた文字列を出力する**
（s は ASCII で改行で始まらない文字列。改行で始まると、逆にした文字列が改行で終わり、`puts` が改行を足さない）。
`reverse_rb_utf8` の系。 -/
theorem reverse_rb (m : IntMode) (s : String) (_hs : isAscii s = true) (hn : s.toList.head? ≠ some '\n')
    (hm : m = .cruby ∨ s.length ≤ 9223372036854775807) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel (callsProgramE [Palindrome.«reverse», Palindrome.«palindrome?»] [("reverse", [.str s])]) =
        { stdout := revStr s ++ "\n", error := none } :=
  reverse_rb_utf8 m s hn hm

/-- 例: `reverse("日本語")` は `語本日` を出力する（文字を単位に逆にする。CRuby・Spinel とも同じ。harness/utf8_check.rb）。 -/
example (m : IntMode) : ∃ N, ∀ fuel, N ≤ fuel →
    runProgram m fuel (callsProgramE [Palindrome.«reverse», Palindrome.«palindrome?»] [("reverse", [.str "日本語"])]) =
      { stdout := "語本日\n", error := none } := by
  have h := reverse_rb_utf8 m "日本語" (by decide) (.inr (by decide))
  have hr : revStr "日本語" = "語本日" := by decide
  rwa [hr] at h

/-- palindrome.rb そのものは、4つの呼び出しを `puts` する形。 -/
theorem palindrome_program_eq :
    Palindrome.program = callsProgramE [Palindrome.«reverse», Palindrome.«palindrome?»]
      [("reverse", [.str "BalasRuby"]), ("reverse", [.str ""]), ("palindrome?", [.str "level"]),
       ("palindrome?", [.str "spinel"])] := rfl

/-- **palindrome.rb をそのまま実行すると、どちらのモードでも `ybuRsalaB`、空行、`true`、`false` を出力して正常終了する。** -/
theorem palindrome_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel Palindrome.program = { stdout := "ybuRsalaB\n\ntrue\nfalse\n", error := none } := by
  have hm : ∀ s : String, s.length ≤ 9 → m = .cruby ∨ s.length ≤ 9223372036854775807 := fun _ h => .inr (by omega)
  have h := callsProgramE_correct m [Palindrome.«reverse», Palindrome.«palindrome?»]
    [("reverse", [.str "BalasRuby"]), ("reverse", [.str ""]), ("palindrome?", [.str "level"]),
     ("palindrome?", [.str "spinel"])]
    [.str (revStr "BalasRuby"), .str (revStr ""), .bool (decide ("level".toList.reverse = "level".toList)),
     .bool (decide ("spinel".toList.reverse = "spinel".toList))]
    ⟨12, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have hf : ∀ s : String, s.length ≤ 9 → s.length < k' + 2 := fun _ h => by omega
      exact .cons ⟨_, fun call st => denoteArgs_str (by decide) call _ st,
          fun st => reverse_call "BalasRuby" (k' + 1) { mode := m, fuel := k' + 2 } (hm _ (by decide)) (hf _ (by decide)) st⟩
        (.cons ⟨_, fun call st => denoteArgs_str (by decide) call _ st,
          fun st => reverse_call "" (k' + 1) { mode := m, fuel := k' + 2 } (hm _ (by decide)) (hf _ (by decide)) st⟩
        (.cons ⟨_, fun call st => denoteArgs_str (by decide) call _ st,
          fun st => palindrome_call "level" k' { mode := m, fuel := k' + 2 } (hm _ (by decide)) (hf _ (by decide)) st⟩
        (.cons ⟨_, fun call st => denoteArgs_str (by decide) call _ st,
          fun st => palindrome_call "spinel" k' { mode := m, fuel := k' + 2 } (hm _ (by decide)) (hf _ (by decide)) st⟩ .nil)))⟩
  rw [palindrome_program_eq]
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  simp only [expectedLines]
  congr 1

end SpinelSem.Specs.Palindrome
