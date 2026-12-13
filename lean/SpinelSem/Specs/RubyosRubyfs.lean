import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RubyosRubyfs
import SpinelSem.SymConstLemmas
import SpinelSem.IntBitLemmas
import SpinelSem.RangeLemmas

/-!
# tests/programs/rubyos_rubyfs.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RubyosRubyfs.Code.<メソッド名>`）と、
それが評価器と一致すること（`RubyosRubyfs.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RubyosRubyfs.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RubyosRubyfs

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/rubyos_rubyfs.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RubyosRubyfs.program =
      { stdout := "0\n1\n2\n2166136261\n3008825423\n0\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### RubyOS のファイルシステム（lib/rubyfs.rb）の性質

docs/decisions/2026-12-13-rubyos-rubyfs.md。クラスの関数 `RubyFS.blocks_for`・`RubyFS.checksum` は、メソッド表では
`RubyFS.blocks_for`・`RubyFS.checksum` の名前で引く（docs/decisions/2026-12-13-class-consts-functions.md）。
本体の定数 `BLOCK_BYTES` などは `RubyFS::BLOCK_BYTES` を読むので、仕様はその定数の値を前提にする。

- `blocks_for_call`: `RubyFS.blocks_for(bytes)` は `(bytes + 4095)` を 4096 で床除算した値
- `blocks_for_fits`: ブロックの数 `n` は `bytes ≤ 4096 n < bytes + 4096`（足りて、1ブロックより余らない）
- `checksum_call`: `RubyFS.checksum(text)` は、文字の符号の並びの 32 ビットの FNV-1a（`fnv`）
- `checksum_lt`: その値は `0 ≤ sum < 2^32`（ディスクの 32 ビットの欄にそのまま書ける）。意味論の文字列は ASCII だけ
  （`isAscii`。ASCII でない文字列の `getbyte` は意味論の対象外）なので、ASCII の文字列についての定理
-/

/-- AtaDisk・MemoryDisk・RubyFS を定義した後のメソッド表。 -/
abbrev methods : Methods :=
  RubyosRubyfs.«RubyFS».methodsIn (RubyosRubyfs.«MemoryDisk».methodsIn (RubyosRubyfs.«AtaDisk».methodsIn []) ++
      RubyosRubyfs.«AtaDisk».methodsIn []) ++
    (RubyosRubyfs.«MemoryDisk».methodsIn (RubyosRubyfs.«AtaDisk».methodsIn []) ++ RubyosRubyfs.«AtaDisk».methodsIn [])

/-- **`RubyFS.blocks_for(bytes)` の仕様**: `(bytes + BLOCK_BYTES - 1) / BLOCK_BYTES`（`BLOCK_BYTES` が 4096 のとき）。
状態は変えない。Spinel モードでは `bytes + 4096` が int64 に収まる前提。 -/
theorem blocks_for_call (b : Int) (k : Nat) (c : Ctx) (st : St)
    (hK : constGet st.heap "RubyFS::BLOCK_BYTES" = some (.int 4096)) (hm : Fits c.mode (b + 4096)) (hb : 0 ≤ b) :
    table methods (k + 1) "RubyFS.blocks_for" [.int b] c st = (.ok (.int ((b + 4096 - 1).fdiv 4096)), st) := by
  have hf : methods.find? "RubyFS.blocks_for" = some { RubyosRubyfs.RubyFS.«self.blocks_for» with name := "RubyFS.blocks_for" } := by
    with_unfolding_all rfl
  have mono : ∀ z : Int, 0 ≤ z → z ≤ b + 4096 → Fits c.mode z := fun z h0 h1 => by
    rcases hm with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr ⟨by simp only [int64Min]; omega, by omega⟩
  have e : (b + 4096 - 1).fdiv 4096 = (b + 4096 - 1) / 4096 := Int.fdiv_eq_ediv_of_nonneg _ (by decide)
  have hc : ∀ (en : Env) (o : List String) (fr : List Env),
      constM "RubyFS::BLOCK_BYTES" c ⟨en, o, st.heap, fr⟩ = (.ok (.int 4096), ⟨en, o, st.heap, fr⟩) :=
    fun _ _ _ => constM_run hK
  refine table_call_pure { st with env := [("bytes", .int b)] } hf rfl ?_ rfl rfl
  show denote (table methods k) RubyosRubyfs.RubyFS.«self.blocks_for».body c { st with env := [("bytes", .int b)] } = _
  rw [RubyosRubyfs.Code.RubyFS.«self.blocks_for_eq»]
  simp only [RubyosRubyfs.Code.RubyFS.«self.blocks_for», RubyM.bind_run, var_run, bindO_ok, hc,
    lit_run (mono 1 (by omega) (by omega))]
  rw [show Env.lookup [("bytes", Value.int b)] "bytes" = .int b from rfl, binop_int, evalBinOp_add hm, liftE_ok, bindO_ok,
    binop_int, evalBinOp_sub (mono _ (by omega) (by omega)), liftE_ok, bindO_ok, hc, bindO_ok, binop_int,
    evalBinOp_div (by decide) (e ▸ mono _ (by omega) (by omega)), liftE_ok]

/-- **ブロックの数は足りて、余りは1ブロックより少ない**: `n = blocks_for(bytes)` は `bytes ≤ 4096 n < bytes + 4096`
（負の `bytes` でも成り立つ）。 -/
theorem blocks_for_fits (b : Int) :
    b ≤ 4096 * (b + 4096 - 1).fdiv 4096 ∧ 4096 * (b + 4096 - 1).fdiv 4096 < b + 4096 := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  omega

/-- 32 ビットの FNV-1a の1バイト分（Ruby の `((sum ^ byte) * CHECKSUM_PRIME) & 0xFFFF_FFFF`）。 -/
def fnvStep (h b : Nat) : Nat := ((h ^^^ b) * 16777619) % 4294967296

/-- バイトの並びの 32 ビットの FNV-1a（`CHECKSUM_SEED` から始める）。 -/
def fnv (bs : List Nat) : Nat := bs.foldl fnvStep 2166136261

/-- 文字列の文字の符号の並び（意味論の文字列は ASCII なので、バイトの並びと同じ）。 -/
def strBytes (t : String) : List Nat := t.toList.map Char.toNat

theorem fnvStep_lt (h b : Nat) : fnvStep h b < 4294967296 := Nat.mod_lt _ (by decide)

theorem foldl_fnvStep_lt (h : Nat) (hh : h < 4294967296) (bs : List Nat) : bs.foldl fnvStep h < 4294967296 := by
  induction bs generalizing h with
  | nil => simpa using hh
  | cons b bs ih => exact ih _ (fnvStep_lt h b)

/-- **チェックサムは 32 ビットに収まる**: どのバイトの並びでも `0 ≤ fnv bs < 2^32`（Nat なので 0 以上）。 -/
theorem fnv_lt (bs : List Nat) : fnv bs < 2 ^ 32 := foldl_fnvStep_lt _ (by decide) bs

theorem foldl_take_succ (f : Nat → Nat → Nat) (a : Nat) (bs : List Nat) (i : Nat) (h : i < bs.length) :
    (bs.take (i + 1)).foldl f a = f ((bs.take i).foldl f a) (bs[i]'h) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.foldl_append]
  rfl

theorem getbyte_run (m : IntMode) (s : String) (ha : isAscii s = true) (i : Nat) (h : i < s.toList.length) :
    evalSend m (.str s) "getbyte" [.int i] = .ok (.int (s.toList[i]).toNat) := by
  have h0 : ¬ ((i : Int) < 0) := by omega
  have h' : (i : Int) < s.toList.length := by omega
  simp only [evalSend, evalSendMore, strQueryNames, strSendMore]
  simp [h0, h', h, ha]

theorem bytesize_run (m : IntMode) (s : String) (ha : isAscii s = true) :
    evalSend m (.str s) "bytesize" [] = .ok (.int s.toList.length) := by
  simp [evalSend, evalSendMore, strQueryNames, strSendMore, ha]

/-- 1 バイト分の計算を Integer の演算で書いた形が `fnvStep` になる（掛け算は int64 に収まる）。 -/
theorem fnv_int_step (h b : Nat) (hh : h < 4294967296) (hb : b < 128) :
    intAnd (((intXor (h : Int) (b : Int)) * 16777619)) 4294967295 = ((fnvStep h b : Nat) : Int) ∧
      (h ^^^ b) < 4294967296 := by
  have hx : h ^^^ b < 2 ^ 32 := Nat.xor_lt_two_pow (by simpa using hh) (by omega)
  refine ⟨?_, by simpa using hx⟩
  have e1 : intXor (h : Int) (b : Int) = ((h ^^^ b : Nat) : Int) := rfl
  have e2 : (4294967295 : Int) = 2 ^ 32 - 1 := by decide
  rw [e1, e2, intAnd_pow_sub_one]
  show (((h ^^^ b : Nat) : Int) * ((16777619 : Nat) : Int)) % ((2 ^ 32 : Nat) : Int) = (((h ^^^ b) * 16777619 % 4294967296 : Nat) : Int)
  rw [← Int.natCast_mul, ← Int.natCast_emod]

theorem checksum_call (t : String) (ha : isAscii t = true) (k : Nat) (c : Ctx) (st : St)
    (hS : constGet st.heap "RubyFS::CHECKSUM_SEED" = some (.int 2166136261))
    (hP : constGet st.heap "RubyFS::CHECKSUM_PRIME" = some (.int 16777619))
    (hfuel : t.toList.length < c.fuel) (hn : t.toList.length < 9223372036854775807) :
    table methods (k + 1) "RubyFS.checksum" [.str t] c st = (.ok (.int (fnv (strBytes t))), st) := by
  have hf : methods.find? "RubyFS.checksum" = some { RubyosRubyfs.RubyFS.«self.checksum» with name := "RubyFS.checksum" } := by
    with_unfolding_all rfl
  have fits : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
  have hcS : ∀ (en : Env) (o : List String) (fr : List Env),
      constM "RubyFS::CHECKSUM_SEED" c ⟨en, o, st.heap, fr⟩ = (.ok (.int 2166136261), ⟨en, o, st.heap, fr⟩) :=
    fun _ _ _ => constM_run hS
  have hcP : ∀ (en : Env) (o : List String) (fr : List Env),
      constM "RubyFS::CHECKSUM_PRIME" c ⟨en, o, st.heap, fr⟩ = (.ok (.int 16777619), ⟨en, o, st.heap, fr⟩) :=
    fun _ _ _ => constM_run hP
  refine table_call_pure' hf rfl ?_
  show ∃ st2, denote (table methods k) RubyosRubyfs.RubyFS.«self.checksum».body c { st with env := [("text", .str t)] } = _ ∧ _
  rw [RubyosRubyfs.Code.RubyFS.«self.checksum_eq»]
  simp only [RubyosRubyfs.Code.RubyFS.«self.checksum», RubyM.bind_run, var_run, bindO_ok, hcS, assign_run,
    lit_run (fits 0 (by omega) (by omega))]
  have hlt : ∀ (e : Env), ((e.set "sum" (Value.int 2166136261)).set "index" (Value.int 0)).lookup "text" = e.lookup "text" := by
    intro e; rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide)]
  rw [hlt, show Env.lookup [("text", Value.str t)] "text" = .str t from rfl, dispatch_str (table methods k) t "bytesize" [], bytesize_run _ _ ha, liftE_ok,
    bindO_ok]
  generalize hW : whileM _ _ c _ = W
  let n : Nat := t.toList.length
  let bs := strBytes t
  have hn' : n < 9223372036854775807 := hn
  have hbsl : bs.length = n := by simp [bs, n, strBytes]
  have hbi : ∀ i (h : i < n), bs[i]'(by omega) = (t.toList[i]'h).toNat := by intro i h; simp [bs, strBytes]
  have hasc : ∀ i (h : i < n), (t.toList[i]'h).toNat < 128 := by
    intro i h
    have := List.all_eq_true.mp ha (t.toList[i]'h) (List.getElem_mem h)
    simpa using this
  let P : St → Prop := fun s => s.out = st.out ∧ s.heap = st.heap ∧ ∃ i : Nat, i ≤ n ∧ s.env.lookup "text" = .str t ∧
    s.env.lookup "index" = .int i ∧ s.env.lookup "size" = .int n ∧
    s.env.lookup "sum" = .int ((bs.take i).foldl fnvStep 2166136261 : Nat)
  let Q : St → Prop := fun s => s.out = st.out ∧ s.heap = st.heap ∧ s.env.lookup "sum" = .int (fnv bs : Nat)
  let μ : St → Nat := fun s => match s.env.lookup "index" with
    | .int i => ((n : Int) - i).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨rfl, rfl, 0, by omega, ?_, ?_, ?_, ?_⟩
    · show Env.lookup (Env.set (Env.set (Env.set [("text", Value.str t)] "sum" _) "index" _) "size" _) "text" = _
      rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide)]
      rfl
    · simp [Env.lookup_set_of_ne, Env.lookup_set_self]
    · show Env.lookup (Env.set _ "size" _) "size" = _
      rw [Env.lookup_set_self]
    · simp [Env.lookup_set_of_ne, Env.lookup_set_self]
  case μ0 =>
    simp only [μ, Env.lookup_set_of_ne _ _ (show "index" ≠ "size" by decide), Env.lookup_set_self]
    omega
  case step =>
    clear hW
    rintro s ⟨hout, hheap, i, hin, htx, hix, hsz, hsum⟩
    refine ⟨.bool (decide ((i : Int) < n)), s, ?_, ?_, ?_⟩
    · simp [RubyM.bind_run, var_run, hix, hsz, binop_int, evalBinOp_lt, liftE_ok]
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hi : i < n := by omega
      obtain ⟨hnew, hx⟩ := fnv_int_step ((bs.take i).foldl fnvStep 2166136261) (t.toList[i]'hi).toNat
        (foldl_fnvStep_lt _ (by decide) _) (hasc i hi)
      have hmul : Fits c.mode (intXor (((bs.take i).foldl fnvStep 2166136261 : Nat) : Int) ((t.toList[i]'hi).toNat : Int) * 16777619) :=
        fits _ (by
          show (0:Int) ≤ (((_ ^^^ _ : Nat) : Int)) * 16777619
          omega) (by
          show (((_ ^^^ _ : Nat) : Int)) * 16777619 ≤ 9223372036854775807
          omega)
      have hs' : s = ⟨s.env, s.out, st.heap, s.frames⟩ := by cases s; simp_all
      refine ⟨.int ((i : Int) + 1),
        { s with env := (s.env.set "sum" (.int ((fnvStep ((bs.take i).foldl fnvStep 2166136261) (t.toList[i]'hi).toNat : Nat) : Int))).set "index" (.int ((i : Int) + 1)) },
        ?_, ?_, ?_⟩
      · rw [hs']
        simp only [RubyM.bind_run, var_run, hsum, htx, hix, bindO_ok, dispatch_str (table methods k) t "getbyte" [.int i],
          getbyte_run _ _ ha i hi, liftE_ok, dispatch_int (table methods k) _ "^", evalSend_int_xor, hcP, binop_int,
          evalBinOp_mul hmul, lit_run (fits 4294967295 (by omega) (by omega)), dispatch_int (table methods k) _ "&", evalSend_int_and, hnew, assign_run,
          Env.lookup_set_of_ne _ _ (show "index" ≠ "sum" by decide), lit_run (fits 1 (by omega) (by omega)),
          evalBinOp_add (fits ((i : Int) + 1) (by omega) (by omega))]
      · refine ⟨hout, hheap, i + 1, by omega, ?_, ?_, ?_, ?_⟩
        · show Env.lookup (Env.set (Env.set s.env "sum" _) "index" _) "text" = _
          rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide)]; exact htx
        · show Env.lookup (Env.set _ "index" _) "index" = _
          rw [Env.lookup_set_self]; push_cast; rfl
        · show Env.lookup (Env.set (Env.set s.env "sum" _) "index" _) "size" = _
          rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide)]; exact hsz
        · show Env.lookup (Env.set (Env.set s.env "sum" _) "index" _) "sum" = _
          rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self, foldl_take_succ _ _ _ _ (by omega), hbi i hi]
      · simp only [μ, Env.lookup_set_self, hix]
        omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not] at hc
      have hi : i = n := by omega
      refine ⟨hout, hheap, ?_⟩
      rw [hsum, hi, ← hbsl, List.take_length]
      rfl
  obtain ⟨s', rfl, hq, hh, hsm⟩ := hres
  refine ⟨s', ?_, hq, hh⟩
  rw [bindO_ok, hsm]

/-- **`RubyFS.checksum(text)` は 32 ビットに収まる**: 返す値は `0 ≤ sum < 2^32`（ディスクの 32 ビットの欄にそのまま書ける）。 -/
theorem checksum_lt (t : String) (ha : isAscii t = true) (k : Nat) (c : Ctx) (st : St)
    (hS : constGet st.heap "RubyFS::CHECKSUM_SEED" = some (.int 2166136261))
    (hP : constGet st.heap "RubyFS::CHECKSUM_PRIME" = some (.int 16777619))
    (hfuel : t.toList.length < c.fuel) (hn : t.toList.length < 9223372036854775807) :
    ∃ sum : Int, table methods (k + 1) "RubyFS.checksum" [.str t] c st = (.ok (.int sum), st) ∧ 0 ≤ sum ∧ sum < 2 ^ 32 :=
  ⟨_, checksum_call t ha k c st hS hP hfuel hn, by omega, by have := fnv_lt (strBytes t); omega⟩

end SpinelSem.Specs.RubyosRubyfs
