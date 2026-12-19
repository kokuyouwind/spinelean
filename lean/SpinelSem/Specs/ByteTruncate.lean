import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ByteTruncate
import SpinelSem.ByteStrLemmas
import SpinelSem.ReturnLemmas
import SpinelSem.LogicLemmas

/-!
# tests/programs/byte_truncate.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ByteTruncate.Code.<メソッド名>`）と、
それが評価器と一致すること（`ByteTruncate.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ByteTruncate.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ByteTruncate

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/byte_truncate.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ByteTruncate.program =
      { stdout := "héllo日本\nhéllo日本\nhéllo日\nhéllo日\nhéllo\nh\nh\n\nab\ntrue\nfalse\n[104, 195, 169, 108, 108, 111, 230, 151]\nhéllo?\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- `truncate_bytes(s, n)` の仕様: 結果 `t` は正しい UTF-8 の文字列（Lean の `String`）で、そのバイトは `s` のバイトの先頭 `k` バイト（`k ≤ n`）。
  `k` より長く `n` 以下の先頭はどれも正しい UTF-8 でない（文字の途中で切れる）ので、`k` は `n` バイト以内でいちばん長い。 -/
def TruncSpec (s : String) (n : Nat) (t : String) : Prop :=
  ∃ k, k ≤ n ∧ strBytes t = (strBytes s).take k ∧
    ∀ j, k < j → j ≤ n → j ≤ (strBytes s).length → bytesUtf8? ((strBytes s).take j) = none

/-- 変数 `t` の値: 先頭 `m` バイトを `byteslice` で切ったもの（正しければ `.str`、壊れていればヒープのバイト列）。 -/
def TVal (s : String) (h : Heap) (v : Value) (m : Nat) : Prop :=
  (∃ u, v = .str u ∧ bytesUtf8? ((strBytes s).take m) = some u) ∨
  (∃ a, v = .ref "String" a ∧ h[a]? = some (.byteStr .utf8 ((strBytes s).take m)) ∧ bytesUtf8? ((strBytes s).take m) = none)

/-- `byteslice` の結果を作る `mkBytesO` は `TVal` を満たす値を返し、変数と出力を変えない。 -/
theorem tval_mk (s : String) (m : Nat) (st : St) :
    ∃ v st', mkBytesO .utf8 ((strBytes s).take m) st = (.ok v, st') ∧ TVal s st'.heap v m ∧
      st'.env = st.env ∧ st'.out = st.out := by
  cases hb : bytesUtf8? ((strBytes s).take m) with
  | some u => exact ⟨.str u, st, mkBytesO_utf8_some hb st, .inl ⟨u, rfl, hb⟩, rfl, rfl⟩
  | none =>
    refine ⟨_, _, mkBytesO_utf8_none hb st, .inr ⟨st.heap.length, rfl, ?_, hb⟩, rfl, rfl⟩
    simp

/-- **`truncate_bytes` の仕様**: `Fits` に収まる `n` について、`truncate_bytes(s, n)` は壊れていない文字列 `t` を返し
  （`byteslice` が作る壊れた文字列を返すことはない）、`t` は `TruncSpec` を満たす。何も出力しない。 -/
theorem truncate_bytes_spec (s : String) (n : Nat) (call : Callee) (c : Ctx) (st : St)
    (hfit : Fits c.mode n) (hfuel : n < c.fuel) :
    ∃ t st', (ByteTruncate.Code.«truncate_bytes» call c { st with env := [("s", .str s), ("n", .int n)] } = (.ok (.str t), st') ∨
        ByteTruncate.Code.«truncate_bytes» call c { st with env := [("s", .str s), ("n", .int n)] } = (.error (.ret (.str t)), st')) ∧
      st'.out = st.out ∧ TruncSpec s n t := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hlt : ∀ m, ∀ b ∈ (strBytes s).take m, b < 256 := fun m b hb => strBytes_lt s b (List.mem_of_mem_take hb)
  simp only [ByteTruncate.Code.«truncate_bytes», RubyM.bind_run, bindO_ok, var_run, rubym, lit_run hc0, ite_true, ite_false,
    Env.lookup_cons, Env.lookup_nil, dispatch_str_bytesize, binop_int, evalBinOp_le, liftE]
  by_cases hle : ((strBytes s).length : Int) ≤ n
  · refine ⟨s, { st with env := [("s", .str s), ("n", .int n)] }, .inr ?_, rfl, ?_⟩
    · simp [hle, returnM_run]
    · refine ⟨(strBytes s).length, by omega, by simp, fun j h1 _ h3 => absurd h3 (by omega)⟩
  · simp only [hle, decide_false, truthy_bool, Bool.false_eq_true, ite_false]
    rw [dispatch_str_byteslice0 call s n (by omega), Int.toNat_natCast]
    obtain ⟨t0, st0, hmk, ht0, hen0, hout0⟩ := tval_mk s n { st with env := [("s", .str s), ("n", .int n)] }
    rw [hmk, bindO_ok]
    generalize hW : whileM _ _ c _ = W
    let P : St → Prop := fun x => x.out = st.out ∧ x.env.lookup "s" = .str s ∧ ∃ m : Nat, m ≤ n ∧
      x.env.lookup "n" = .int m ∧ TVal s x.heap (x.env.lookup "t") m ∧
      ∀ j, m < j → j ≤ n → bytesUtf8? ((strBytes s).take j) = none
    let Q : St → Prop := fun x => x.out = st.out ∧ ∃ m : Nat, m ≤ n ∧ ∃ u, x.env.lookup "t" = .str u ∧
      bytesUtf8? ((strBytes s).take m) = some u ∧ ∀ j, m < j → j ≤ n → bytesUtf8? ((strBytes s).take j) = none
    let μ : St → Nat := fun x => match x.env.lookup "n" with
      | .int m => m.toNat
      | _ => 0
    have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
    case p0 =>
      refine ⟨by simp [hout0], by simp [hen0, Env.lookup_set_of_ne, Env.lookup_cons], n, Nat.le_refl _,
        by simp [hen0, Env.lookup_set_of_ne, Env.lookup_cons], by simpa [Env.lookup_set_self] using ht0,
        fun j h1 h2 => absurd h2 (by omega)⟩
    case μ0 =>
      simp [μ, hen0, Env.lookup_set_of_ne, Env.lookup_cons]
      omega
    case step =>
      clear hW
      rintro x ⟨hout, hs, m, hmn, hn, ht, hbad⟩
      rcases ht with ⟨u, htu, hu⟩ | ⟨a, hta, hga, hnone⟩
      · refine ⟨.bool false, x, ?_, fun h => absurd h (by simp), fun _ => ⟨hout, m, hmn, u, htu, hu, hbad⟩⟩
        simp only [RubyM.bind_run, var_run, htu, bindO_ok, dispatch_str_valid_encoding, notM_run, truthy_bool, Bool.not_true]
      · have hm0 : m ≠ 0 := by rintro rfl; simp [bytesUtf8?_nil] at hnone
        refine ⟨.bool true, x, ?_, fun _ => ?_, fun h => absurd h (by simp)⟩
        · simp only [RubyM.bind_run, var_run, hta, bindO_ok, dispatch_bytes_valid_encoding call a _ hga hnone, notM_run,
            truthy_bool, Bool.not_false]
        · have hcast : ((m : Int) - 1) = ((m - 1 : Nat) : Int) := by omega
          have htn : ((m : Int) - 1).toNat = m - 1 := by omega
          have hfm : Fits c.mode ((m : Int) - 1) := by
            rcases hfit with h | h
            · exact .inl h
            · exact .inr ⟨by simp [int64Min] at *; omega, by omega⟩
          obtain ⟨t1, x1, hmk1, ht1, hen1, hout1⟩ := tval_mk s (m - 1) { x with env := x.env.set "n" (.int ((m : Int) - 1)) }
          refine ⟨t1, { x1 with env := x1.env.set "t" t1 }, ?_, ⟨?_, ?_, m - 1, by omega, ?_, ?_, ?_⟩, ?_⟩
          · simp only [RubyM.bind_run, var_run, hn, lit_run hc1, binop_int, evalBinOp_sub hfm, liftE, bindO_ok,
              assign_run, lit_run hc0, Env.lookup_set_self, Env.lookup_set_of_ne _ _ (show "s" ≠ "n" by decide), hs,
              dispatch_str_byteslice0 call s _ (show (0 : Int) ≤ (m : Int) - 1 by omega), htn, hmk1]
          · simp [hout1, hout]
          · simp [hen1, Env.lookup_set_of_ne, hs]
          · simp [hen1, Env.lookup_set_of_ne, Env.lookup_set_self, hcast]
          · simpa [Env.lookup_set_self] using ht1
          · intro j h1 h2
            by_cases hj : j = m
            · subst hj; exact hnone
            · exact hbad j (by omega) h2
          · simp only [μ, hen1, Env.lookup_set_of_ne _ _ (show "n" ≠ "t" by decide), Env.lookup_set_self, hn]
            omega
    obtain ⟨x', hW', hout', m, hmn, u, htu, hu, hbad⟩ := hres
    rw [hW', bindO_ok]
    exact ⟨u, x', .inl (by rw [htu]), hout', m, hmn, strBytes_of_bytesUtf8 hu (hlt m), fun j h1 h2 _ => hbad j h1 h2⟩


#print axioms SpinelSem.Specs.ByteTruncate.truncate_bytes_spec

end SpinelSem.Specs.ByteTruncate
