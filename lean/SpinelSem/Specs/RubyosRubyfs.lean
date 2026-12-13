import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RubyosRubyfs
import SpinelSem.SymConstLemmas
import SpinelSem.IntBitLemmas
import SpinelSem.RangeLemmas
import SpinelSem.HeapLemmas
import SpinelSem.YieldLemmas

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
- `mark_table_call`: `mark_table(block, value)` は表 `@table` の `block` 番目を `value` にして、`@table_dirty` に印をつける
- `free_unclaimed_call`: 空きブロックの数え直し `free_unclaimed_blocks` は、データ領域のうちどのファイルも持っていないブロック
  （`@claimed[j]` が false）をすべて表で FREE にし、`@free_blocks` をその数（`freeCount`）にする。ほかのインスタンス変数・
  ファイルが持つブロックの表の欄・定数は変えない
- `freeCount_eq_free_entries`: ファイルが持つブロックの欄が FREE でなければ、数え直したあとの `@free_blocks` は
  表で FREE のデータ領域のブロックの数に等しい（空きの数と表が食い違わない）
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

/-! ### 空きブロックの数え直し -/

theorem arrSet_lt {ys : List Value} {i : Nat} (h : i < ys.length) (v : Value) : arrSet ys i v = .ok (ys.set i v) := by
  have h1 : ¬ ((i : Int) < 0) := by omega
  have h2 : (i : Int) < ys.length := by omega
  simp [arrSet, normIndex, h1, h2]

theorem arrSet_nonneg (ys : List Value) (i : Nat) (v : Value) : ∃ zs, arrSet ys i v = .ok zs := by
  have h1 : ¬ ((i : Int) < 0) := by omega
  unfold arrSet
  simp only [normIndex, h1, ite_false]
  split <;> exact ⟨_, rfl⟩

theorem constGet_set_arr {h : Heap} {a : Nat} {ys : List Value} (ha : arrGet h a = some ys) (zs : List Value)
    (x : String) : constGet (h.set a (.arr zs)) x = constGet h x := by
  induction h generalizing a with
  | nil => simp [arrGet] at ha
  | cons o h ih =>
    cases a with
    | zero =>
      have : o = .arr ys := by
        unfold arrGet at ha; split at ha <;> simp_all
      subst this; simp [constGet]
    | succ a =>
      have ha' : arrGet h a = some ys := by simpa [arrGet] using ha
      cases o <;> simp [constGet, ih ha']

theorem constGet_set_fields {h : Heap} {a : Nat} {fs : List (String × Value)} (ha : fieldsGet h a = some fs)
    (gs : List (String × Value)) (x : String) : constGet (h.set a (.fields gs)) x = constGet h x := by
  induction h generalizing a with
  | nil => simp [fieldsGet] at ha
  | cons o h ih =>
    cases a with
    | zero =>
      have : o = .fields fs := by
        unfold fieldsGet at ha; split at ha <;> simp_all
      subst this; simp [constGet]
    | succ a =>
      have ha' : fieldsGet h a = some fs := by simpa [fieldsGet] using ha
      cases o <;> simp [constGet, ih ha']

theorem selfVal_of {c : Ctx} {st : St} {v : Value} (h : List.lookup selfKey st.env = some v) :
    selfVal c st = (.ok v, st) := by
  simp [selfVal, evalSelf, h, liftE]

theorem fieldsGet_of_getElem? {h h' : Heap} {a : Nat} (e : h'[a]? = h[a]?) : fieldsGet h' a = fieldsGet h a := by
  simp [fieldsGet, e]

theorem arrGet_of_getElem? {h h' : Heap} {a : Nat} (e : h'[a]? = h[a]?) : arrGet h' a = arrGet h a := by
  simp [arrGet, e]

/-- ブロック `j` がデータ領域（`d` から）にあって、どのファイルも持っていない（`@claimed[j]` が false）。 -/
def unclaimed (d : Nat) (cl : List Bool) (j : Nat) : Bool := decide (d ≤ j) && cl[j]? == some false

/-- `i` より前の、どのファイルも持っていないデータ領域のブロックの数。 -/
def freeCount (d : Nat) (cl : List Bool) (i : Nat) : Nat := ((List.range i).filter (unclaimed d cl)).length

/-- 表 `tb` の、`i` より前のどのファイルも持っていないデータ領域のブロックを FREE（0）にしたもの。 -/
def freedTo (d : Nat) (cl : List Bool) (tb : List Int) (i : Nat) : List Int :=
  tb.mapIdx fun j x => if j < i ∧ unclaimed d cl j = true then 0 else x

theorem freeCount_succ (d : Nat) (cl : List Bool) (i : Nat) :
    freeCount d cl (i + 1) = freeCount d cl i + if unclaimed d cl i then 1 else 0 := by
  simp only [freeCount, List.range_succ, List.filter_append, List.length_append]
  cases h : unclaimed d cl i <;> simp [h]

theorem freedTo_length (d : Nat) (cl : List Bool) (tb : List Int) (i : Nat) : (freedTo d cl tb i).length = tb.length := by
  simp [freedTo]

theorem freedTo_getElem (d : Nat) (cl : List Bool) (tb : List Int) (i j : Nat) (h : j < tb.length) :
    (freedTo d cl tb i)[j]'(by simpa [freedTo_length] using h) = if j < i ∧ unclaimed d cl j = true then 0 else tb[j] := by
  simp [freedTo]

theorem freedTo_succ_of_false {d : Nat} {cl : List Bool} (tb : List Int) {i : Nat} (hu : unclaimed d cl i = false) :
    freedTo d cl tb (i + 1) = freedTo d cl tb i := by
  apply List.ext_getElem (by simp [freedTo_length])
  intro j h1 h2
  rw [freedTo_getElem _ _ _ _ _ (by simpa [freedTo_length] using h1), freedTo_getElem _ _ _ _ _ (by simpa [freedTo_length] using h1)]
  by_cases hj : j = i
  · subst hj; simp [hu]
  · have : j < i + 1 ↔ j < i := by omega
    simp only [this]

theorem freedTo_succ_of_true {d : Nat} {cl : List Bool} (tb : List Int) {i : Nat} (hu : unclaimed d cl i = true) :
    freedTo d cl tb (i + 1) = (freedTo d cl tb i).set i 0 := by
  apply List.ext_getElem (by simp [freedTo_length])
  intro j h1 h2
  rw [freedTo_getElem _ _ _ _ _ (by simpa [freedTo_length] using h1), List.getElem_set]
  by_cases hj : i = j
  · subst hj; simp [hu]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hj), freedTo_getElem _ _ _ _ _ (by simpa [freedTo_length] using h1)]
    have : j < i + 1 ↔ j < i := by omega
    simp only [this]

theorem freeCount_start (d : Nat) (cl : List Bool) : freeCount d cl d = 0 := by
  simp only [freeCount, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range, unclaimed]
  intro j hj; simp; omega

theorem freedTo_start (d : Nat) (cl : List Bool) (tb : List Int) : freedTo d cl tb d = tb := by
  apply List.ext_getElem (by simp [freedTo_length])
  intro j h1 h2
  rw [freedTo_getElem _ _ _ _ _ h2]
  simp only [unclaimed, Bool.and_eq_true, decide_eq_true_eq]
  split <;> first | omega | rfl

theorem freeCount_le (d : Nat) (cl : List Bool) (i : Nat) : freeCount d cl i ≤ i := by
  have := List.length_filter_le (unclaimed d cl) (List.range i)
  simpa [freeCount] using this

theorem fieldsGet_lt {h : Heap} {a : Nat} {fs : List (String × Value)} (hg : fieldsGet h a = some fs) : a < h.length := by
  apply Decidable.byContradiction; intro hh
  have : h[a]? = none := List.getElem?_eq_none (by omega)
  simp [fieldsGet, this] at hg

/-- **`mark_table(block, value)` の仕様**: 表 `@table` の `block` 番目を `value` にし、`@table_dirty` に印をつける
（`@table_dirty` は配列のまま。ほかの番地は変えない）。 -/
theorem mark_table_call (r at_ ad : Nat) (fs : List (String × Value)) (tb : List Int) (b : Nat) (v : Int) (k : Nat)
    (c : Ctx) (st : St) (hf : fieldsGet st.heap r = some fs)
    (htv : Env.lookup fs "@table" = .ref "Array" at_) (hdv : Env.lookup fs "@table_dirty" = .ref "Array" ad)
    (ht : arrGet st.heap at_ = some (tb.map .int)) (hd : ∃ ys, arrGet st.heap ad = some ys) (hb : b < tb.length)
    (hK : constGet st.heap "RubyFS::TABLE_ENTRIES_PER_SECTOR" = some (.int 128)) (hne : at_ ≠ ad)
    (hbm : b < 9223372036854775807) :
    ∃ H, table methods (k + 1) (methodKey "RubyFS" "mark_table") [.ref "RubyFS" r, .int b, .int v] c st =
        (.ok (.bool true), { st with heap := H }) ∧
      arrGet H at_ = some ((tb.set b v).map .int) ∧ (∃ ys, arrGet H ad = some ys) ∧ H.length = st.heap.length ∧
      (∀ q, q ≠ at_ → q ≠ ad → H[q]? = st.heap[q]?) ∧ ∀ x, constGet H x = constGet st.heap x := by
  have hfind : methods.find? (methodKey "RubyFS" "mark_table") =
      some (ClassMember.toMethod "RubyFS" (.defn RubyosRubyfs.RubyFS.«mark_table»)) := by
    with_unfolding_all rfl
  obtain ⟨ys, hd⟩ := hd
  have hbl : (b : Int) < (tb.map Value.int).length := by simp; omega
  obtain ⟨zs, hzs⟩ := arrSet_nonneg ys (b / 128) (.bool true)
  let H1 := st.heap.set at_ (.arr ((tb.map Value.int).set b (.int v)))
  let H := H1.set ad (.arr zs)
  have hal := arrGet_lt ht
  have hdl := arrGet_lt hd
  have hb' : b < (tb.map Value.int).length := by simpa using hb
  let E : Env := [(selfKey, .ref "RubyFS" r), ("block", .int b), ("value", .int v)]
  have hr : curRef E = some r := rfl
  have hr1 : curRef ({ st with env := E }.setHeap at_ (.arr ((tb.map Value.int).set b (.int v)))).env = some r := hr
  have hf1 : fieldsGet H1 r = some fs := by
    rw [fieldsGet_set_ne (fieldsGet_arrGet_ne hf ht)]; exact hf
  have hc : ∀ (en : Env) (o : List String) (fr : List Env),
      constM "RubyFS::TABLE_ENTRIES_PER_SECTOR" c ⟨en, o, H1, fr⟩ = (.ok (.int 128), ⟨en, o, H1, fr⟩) :=
    fun _ _ _ => constM_run (by rw [constGet_set_arr ht]; exact hK)
  have hb : denote (table methods k) (ClassMember.toMethod "RubyFS" (.defn RubyosRubyfs.RubyFS.«mark_table»)).body c
      { st with env := E } = (.ok (.bool true), { st with env := E, heap := H }) := by
    show denote (table methods k) RubyosRubyfs.RubyFS.«mark_table».body c _ = _
    rw [RubyosRubyfs.Code.RubyFS.«mark_table_eq»]
    simp only [RubyosRubyfs.Code.RubyFS.«mark_table», RubyM.bind_run, ivar, ivarO_ref (st := { st with env := E }) hr hf, bindO_ok, var_run]
    rw [htv, show E.lookup "block" = .int b from rfl, show E.lookup "value" = .int v from rfl,
      dispatch_array, arr_set_run (st := ⟨E, st.out, st.heap, st.frames⟩) rfl ht (arrSet_lt hb' _), bindO_ok]
    simp only [St.setHeap]
    rw [ivarO_ref (st := ⟨E, st.out, H1, st.frames⟩) hr hf1, bindO_ok, hdv, hc, bindO_ok]
    have e : (b : Int).fdiv 128 = ((b / 128 : Nat) : Int) := by rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
    have hd1 : arrGet H1 ad = some ys := by rw [arrGet_set_ne hne]; exact hd
    rw [show ({ env := E, out := st.out, heap := H1, frames := st.frames } : St).env.lookup "block" = .int b from rfl,
      binop_int, evalBinOp_div (by decide) (e ▸ fits_of_nonneg (by omega) (by omega)), liftE_ok, bindO_ok, e,
      dispatch_array, arr_set_run (st := ⟨E, st.out, H1, st.frames⟩) rfl hd1 hzs]
    rfl
  refine ⟨H, ?_, ?_, ⟨zs, ?_⟩, ?_, ?_, ?_⟩
  · rw [table_call hfind rfl hb]
  · show arrGet (H1.set ad _) at_ = _
    rw [arrGet_set_ne (Ne.symm hne), arrGet_set_self hal]; simp [List.map_set]
  · exact arrGet_set_self (by simpa [H1] using hdl) zs
  · simp [H, H1]
  · intro q h1 h2
    simp [H, H1, Ne.symm h1, Ne.symm h2]
  · intro x
    show constGet (H1.set ad _) x = _
    rw [constGet_set_arr (by rw [arrGet_set_ne hne]; exact hd), constGet_set_arr ht]


/-- **空きブロックの数え直し（`free_unclaimed_blocks`）の仕様**: データ領域（`@data_start` から `@total_blocks` の前まで）の
ブロックのうち、どのファイルも持っていない（`@claimed[j]` が false の）ものをすべて表で FREE（0）にし、`@free_blocks` を
その数にする。ほかのインスタンス変数・ファイルが持つブロックの表の欄・定数は変えない。 -/
theorem free_unclaimed_call (r at_ ad ac : Nat) (fs : List (String × Value)) (tb : List Int) (cl : List Bool)
    (d T : Nat) (k : Nat) (c : Ctx) (st : St) (hf : fieldsGet st.heap r = some fs)
    (htv : Env.lookup fs "@table" = .ref "Array" at_) (hdv : Env.lookup fs "@table_dirty" = .ref "Array" ad)
    (hcv : Env.lookup fs "@claimed" = .ref "Array" ac)
    (hds : Env.lookup fs "@data_start" = .int d) (htot : Env.lookup fs "@total_blocks" = .int T)
    (ht : arrGet st.heap at_ = some (tb.map .int)) (hd : ∃ ys, arrGet st.heap ad = some ys)
    (hc : arrGet st.heap ac = some (cl.map .bool)) (htl : tb.length = T) (hcl : cl.length = T) (hdT : d ≤ T)
    (hne : at_ ≠ ad) (hne2 : ac ≠ at_) (hne3 : ac ≠ ad)
    (hF : constGet st.heap "RubyFS::FREE" = some (.int 0))
    (hK : constGet st.heap "RubyFS::TABLE_ENTRIES_PER_SECTOR" = some (.int 128))
    (hT : T < 9223372036854775807) (hfuel : T < c.fuel) :
    ∃ H fs', table methods (k + 2) (methodKey "RubyFS" "free_unclaimed_blocks") [.ref "RubyFS" r] c st =
        (.ok .nil, { st with heap := H }) ∧
      fieldsGet H r = some fs' ∧ Env.lookup fs' "@free_blocks" = .int (freeCount d cl T) ∧
      (∀ x, x ≠ "@free_blocks" → Env.lookup fs' x = Env.lookup fs x) ∧
      arrGet H at_ = some ((freedTo d cl tb T).map .int) ∧ arrGet H ac = some (cl.map .bool) ∧
      ∀ x, constGet H x = constGet st.heap x := by
  have hfind : methods.find? (methodKey "RubyFS" "free_unclaimed_blocks") =
      some (ClassMember.toMethod "RubyFS" (.defn RubyosRubyfs.RubyFS.«free_unclaimed_blocks»)) := by
    with_unfolding_all rfl
  have fits : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
  have hrat : at_ ≠ r := fieldsGet_arrGet_ne hf ht
  obtain ⟨ys0, hd0⟩ := hd
  have hrad : ad ≠ r := fieldsGet_arrGet_ne hf hd0
  have hrac : ac ≠ r := fieldsGet_arrGet_ne hf hc
  let E0 : Env := [(selfKey, .ref "RubyFS" r)]
  have hr0 : curRef E0 = some r := rfl
  have hl0 : st.heap.length = st.heap.length := rfl
  -- 本体の最初の2文
  let fs1 := Env.set fs "@free_blocks" (.int 0)
  let st1 : St := { st with env := E0.set "block" (.int d), heap := st.heap.set r (.fields fs1) }
  have hfl : r < st.heap.length := by
    apply Decidable.byContradiction; intro hh
    have : st.heap[r]? = none := List.getElem?_eq_none (by omega)
    simp [fieldsGet, this] at hf
  let P : St → Prop := fun s => s.out = st.out ∧ List.lookup selfKey s.env = some (.ref "RubyFS" r) ∧
    List.lookup ctorKey s.env = none ∧ ∃ (i : Nat) (fs' : List (String × Value)), d ≤ i ∧ i ≤ T ∧
    s.env.lookup "block" = .int i ∧ fieldsGet s.heap r = some fs' ∧
    (∀ x, x ≠ "@free_blocks" → Env.lookup fs' x = Env.lookup fs x) ∧
    Env.lookup fs' "@free_blocks" = .int (freeCount d cl i) ∧
    arrGet s.heap at_ = some ((freedTo d cl tb i).map .int) ∧ (∃ ys, arrGet s.heap ad = some ys) ∧
    arrGet s.heap ac = some (cl.map .bool) ∧ ∀ x, constGet s.heap x = constGet st.heap x
  let Q : St → Prop := fun s => s.out = st.out ∧ ∃ fs' : List (String × Value), fieldsGet s.heap r = some fs' ∧
    (∀ x, x ≠ "@free_blocks" → Env.lookup fs' x = Env.lookup fs x) ∧
    Env.lookup fs' "@free_blocks" = .int (freeCount d cl T) ∧
    arrGet s.heap at_ = some ((freedTo d cl tb T).map .int) ∧
    arrGet s.heap ac = some (cl.map .bool) ∧ ∀ x, constGet s.heap x = constGet st.heap x
  have hbody : ∃ S, denote (table methods (k + 1))
      (ClassMember.toMethod "RubyFS" (.defn RubyosRubyfs.RubyFS.«free_unclaimed_blocks»)).body c { st with env := E0 } =
      (.ok .nil, S) ∧ Q S := by
    show ∃ S, denote (table methods (k + 1)) RubyosRubyfs.RubyFS.«free_unclaimed_blocks».body c _ = _ ∧ _
    rw [RubyosRubyfs.Code.RubyFS.«free_unclaimed_blocks_eq»]
    simp only [RubyosRubyfs.Code.RubyFS.«free_unclaimed_blocks», RubyM.bind_run, lit_run (fits 0 (by omega) (by omega)),
      ivarSet, ivarSetO_ref (st := { st with env := E0 }) hr0 hf, bindO_ok, ivar, St.setHeap,
      assign_run]
    rw [ivarO_ref (st := ⟨E0, st.out, st.heap.set r (.fields (Env.set fs "@free_blocks" (.int 0))), st.frames⟩) hr0
      (fieldsGet_set_self hfl _), bindO_ok,
      Env.lookup_set_of_ne fs (.int 0) (show "@data_start" ≠ "@free_blocks" by decide), hds]
    generalize hW : whileM _ _ c _ = W
    let μ : St → Nat := fun s => match s.env.lookup "block" with
      | .int i => (T - i).toNat
      | _ => 0
    refine whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
    case p0 =>
      refine ⟨rfl, ?_, ?_, d, Env.set fs "@free_blocks" (.int 0), Nat.le_refl d, hdT, Env.lookup_set_self _ _ _,
        fieldsGet_set_self hfl _, ?_, Env.lookup_set_self _ _ _ ▸ by rw [freeCount_start]; rfl, ?_, ⟨ys0, ?_⟩, ?_, ?_⟩
      · rw [lookup_set_ne _ _ (by decide)]; rfl
      · rw [lookup_set_ne _ _ (by decide)]; rfl
      · intro x hx; exact Env.lookup_set_of_ne _ _ hx
      · rw [freedTo_start]; show arrGet (st.heap.set r _) at_ = _; rw [arrGet_set_ne (Ne.symm hrat)]; exact ht
      · show arrGet (st.heap.set r _) ad = _; rw [arrGet_set_ne (Ne.symm hrad)]; exact hd0
      · show arrGet (st.heap.set r _) ac = _; rw [arrGet_set_ne (Ne.symm hrac)]; exact hc
      · intro x; exact constGet_set_fields hf _ x
    case μ0 =>
      simp only [μ, Env.lookup_set_self]
      omega
    case step =>
      clear hW
      rintro s ⟨hout, hself, hctor, i, fs', hdi, hiT, hblk, hfs, hoth, hcnt, hat, ⟨ys, had⟩, hac, hcg⟩
      have hcur : curRef s.env = some r := curRef_self hctor hself
      have hrl : r < s.heap.length := fieldsGet_lt hfs
      refine ⟨.bool (decide ((i : Int) < T)), s, ?_, ?_, ?_⟩
      · simp only [RubyM.bind_run, var_run, hblk, ivar, ivarO_ref hcur hfs, bindO_ok, hoth "@total_blocks" (by decide), htot,
          binop_int, evalBinOp_lt, liftE_ok]
      · intro hlt
        simp only [truthy_bool, decide_eq_true_eq] at hlt
        have hi : i < T := by omega
        obtain ⟨bc, hbc⟩ : ∃ bc, cl[i]? = some bc := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hidx : arrIndex (cl.map Value.bool) i = .bool bc := by
          rw [arrIndex_of_lt _ (by simp; omega)]
          simp only [List.getElem_map]
          rw [List.getElem?_eq_some_iff] at hbc
          rw [hbc.2]
        have hcl1 : Env.lookup fs' "@claimed" = .ref "Array" ac := (hoth _ (by decide)).trans hcv
        have hfit1 : Fits c.mode ((i : Int) + 1) := fits _ (by omega) (by omega)
        cases bc with
        | true =>
          have hu : unclaimed d cl i = false := by simp [unclaimed, hbc]
          refine ⟨.int ((i : Int) + 1), { s with env := s.env.set "block" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
          · simp only [RubyM.bind_run, ivar, ivarO_ref hcur hfs, bindO_ok, hcl1, var_run, hblk, dispatch_array,
              arr_index_run (st := s) rfl hac, hidx, truthy_bool, ↓reduceIte, RubyM.pure_run, lit_run (fits 1 (by omega) (by omega)),
              binop_int, evalBinOp_add hfit1, liftE_ok, assign_run]
          · refine ⟨hout, ?_, ?_, i + 1, fs', by omega, by omega, ?_, hfs, hoth, ?_, ?_, ⟨ys, had⟩, hac, hcg⟩
            · show List.lookup _ (s.env.set _ _) = _; rw [lookup_set_ne _ _ (by decide)]; exact hself
            · show List.lookup _ (s.env.set _ _) = _; rw [lookup_set_ne _ _ (by decide)]; exact hctor
            · show Env.lookup (s.env.set _ _) _ = _; rw [Env.lookup_set_self]; push_cast; rfl
            · rw [freeCount_succ, hu]; simpa using hcnt
            · rw [freedTo_succ_of_false _ hu]; exact hat
          · simp only [μ, Env.lookup_set_self, hblk]; omega
        | false =>
          have hu : unclaimed d cl i = true := by simp [unclaimed, hbc]; omega
          have hil : i < (freedTo d cl tb i).length := by rw [freedTo_length]; omega
          let tv := (freedTo d cl tb i)[i]
          have htidx : arrIndex ((freedTo d cl tb i).map Value.int) i = .int tv := by
            rw [arrIndex_of_lt _ (by simpa using hil)]; simp [tv]
          have htb1 : Env.lookup fs' "@table" = .ref "Array" at_ := (hoth _ (by decide)).trans htv
          have hF' : ∀ (en : Env) (o : List String) (fr : List Env) (hp : Heap), hp = s.heap →
              constM "RubyFS::FREE" c ⟨en, o, hp, fr⟩ = (.ok (.int 0), ⟨en, o, hp, fr⟩) := by
            intro en o fr hp e; subst e; exact constM_run ((hcg _).trans hF)
          have hcnt1 : Fits c.mode ((freeCount d cl i : Int) + 1) :=
            fits _ (by omega) (by have := freeCount_le d cl i; omega)
          have hsucc : ((freeCount d cl (i + 1) : Nat) : Int) = (freeCount d cl i : Int) + 1 := by
            rw [freeCount_succ, hu]; simp
          have hfsH : ∀ H : Heap, H[r]? = s.heap[r]? → fieldsGet H r = some fs' := fun H e => (fieldsGet_of_getElem? e).trans hfs
          by_cases htv0 : tv = 0
          · let fs2 := Env.set fs' "@free_blocks" (.int ((freeCount d cl i : Int) + 1))
            refine ⟨.int ((i : Int) + 1), { s with env := s.env.set "block" (.int ((i : Int) + 1)), heap := s.heap.set r (.fields fs2) },
              ?_, ?_, ?_⟩
            · simp only [RubyM.bind_run, ivar, ivarO_ref hcur hfs, bindO_ok, hcl1, var_run, hblk, dispatch_array,
                arr_index_run (st := s) rfl hac, hidx, truthy_bool, ↓reduceIte, RubyM.pure_run, Bool.false_eq_true,
                lit_run (fits 1 (by omega) (by omega)), htb1, arr_index_run (st := s) rfl hat, htidx, constM_run (st := s) ((hcg _).trans hF), binop_int, evalBinOp_ne,
                liftE_ok, htv0, ne_eq, not_true_eq_false, decide_false, hcnt, evalBinOp_add hcnt1, ivarSet,
                ivarSetO_ref hcur hfs, St.setHeap, evalBinOp_add hfit1, assign_run]
              rfl
            · refine ⟨hout, ?_, ?_, i + 1, fs2, by omega, by omega, ?_, fieldsGet_set_self hrl _, ?_, ?_, ?_, ⟨ys, ?_⟩, ?_, ?_⟩
              · show List.lookup _ (s.env.set _ _) = _; rw [lookup_set_ne _ _ (by decide)]; exact hself
              · show List.lookup _ (s.env.set _ _) = _; rw [lookup_set_ne _ _ (by decide)]; exact hctor
              · show Env.lookup (s.env.set _ _) _ = _; rw [Env.lookup_set_self]; push_cast; rfl
              · intro x hx; show Env.lookup (Env.set fs' _ _) x = _; rw [Env.lookup_set_of_ne _ _ hx]; exact hoth x hx
              · show Env.lookup (Env.set fs' _ _) _ = _; rw [Env.lookup_set_self, hsucc]
              · have hset : (freedTo d cl tb i).set i 0 = freedTo d cl tb i := by
                  have := List.set_getElem_self hil
                  rw [show (freedTo d cl tb i)[i] = 0 from htv0] at this; exact this
                show arrGet (s.heap.set r _) at_ = _
                rw [arrGet_set_ne (Ne.symm hrat), freedTo_succ_of_true _ hu, hset]; exact hat
              · show arrGet (s.heap.set r _) ad = _; rw [arrGet_set_ne (Ne.symm hrad)]; exact had
              · show arrGet (s.heap.set r _) ac = _; rw [arrGet_set_ne (Ne.symm hrac)]; exact hac
              · intro x; show constGet (s.heap.set r _) x = _; rw [constGet_set_fields hfs]; exact hcg x
            · simp only [μ, Env.lookup_set_self, hblk]; omega
          · have hdt1 : Env.lookup fs' "@table_dirty" = .ref "Array" ad := (hoth _ (by decide)).trans hdv
            obtain ⟨H, hmt, hHat, ⟨ys', hHad⟩, hHlen, hHfr, hHc⟩ := mark_table_call r at_ ad fs' (freedTo d cl tb i) i 0 k c s
              hfs htb1 hdt1 hat ⟨ys, had⟩ hil ((hcg _).trans hK) hne (by omega)
            have hfH : fieldsGet H r = some fs' := hfsH H (hHfr r (Ne.symm hrat) (Ne.symm hrad))
            have hdr := dispatch_ref (c := c) (st := s) (table methods (k + 1)) (cls := "RubyFS") r (f := "mark_table")
              (eq_false (by decide)) (eq_false (by decide)) (eq_false (by decide)) [Value.int i, Value.int 0]
              (eq_false (by decide)) (eq_false (by simp [allocName])) (eq_false (by decide))
            let fs2 := Env.set fs' "@free_blocks" (.int ((freeCount d cl i : Int) + 1))
            refine ⟨.int ((i : Int) + 1), { s with env := s.env.set "block" (.int ((i : Int) + 1)), heap := H.set r (.fields fs2) },
              ?_, ?_, ?_⟩
            · simp only [RubyM.bind_run, ivar, ivarO_ref hcur hfs, bindO_ok, hcl1, var_run, hblk, dispatch_array,
                arr_index_run (st := s) rfl hac, hidx, truthy_bool, ↓reduceIte, Bool.false_eq_true,
                lit_run (fits 1 (by omega) (by omega)), htb1, arr_index_run (st := s) rfl hat, htidx,
                constM_run (st := s) ((hcg _).trans hF), binop_int, evalBinOp_ne, liftE_ok, ne_eq, htv0, not_false_eq_true,
                decide_true, selfVal_of hself, hdr, hmt, ivarO_ref (st := { s with heap := H }) hcur hfH, hcnt,
                evalBinOp_add hcnt1, ivarSet, ivarSetO_ref (st := { s with heap := H }) hcur hfH, St.setHeap,
                evalBinOp_add hfit1, assign_run]
              rfl
            · refine ⟨hout, ?_, ?_, i + 1, fs2, by omega, by omega, ?_, fieldsGet_set_self (hHlen ▸ hrl) _, ?_, ?_, ?_, ⟨ys', ?_⟩,
                ?_, ?_⟩
              · show List.lookup _ (s.env.set _ _) = _; rw [lookup_set_ne _ _ (by decide)]; exact hself
              · show List.lookup _ (s.env.set _ _) = _; rw [lookup_set_ne _ _ (by decide)]; exact hctor
              · show Env.lookup (s.env.set _ _) _ = _; rw [Env.lookup_set_self]; push_cast; rfl
              · intro x hx; show Env.lookup (Env.set fs' _ _) x = _; rw [Env.lookup_set_of_ne _ _ hx]; exact hoth x hx
              · show Env.lookup (Env.set fs' _ _) _ = _; rw [Env.lookup_set_self, hsucc]
              · show arrGet (H.set r _) at_ = _
                rw [arrGet_set_ne (Ne.symm hrat), freedTo_succ_of_true _ hu]; exact hHat
              · show arrGet (H.set r _) ad = _; rw [arrGet_set_ne (Ne.symm hrad)]; exact hHad
              · show arrGet (H.set r _) ac = _
                rw [arrGet_set_ne (Ne.symm hrac), arrGet_of_getElem? (hHfr ac hne2 hne3)]; exact hac
              · intro x; show constGet (H.set r _) x = _; rw [constGet_set_fields hfH, hHc]; exact hcg x
            · simp only [μ, Env.lookup_set_self, hblk]; omega
      · intro hlt
        simp only [truthy_bool, decide_eq_false_iff_not] at hlt
        have hi : i = T := by omega
        subst hi
        exact ⟨hout, fs', hfs, hoth, hcnt, hat, hac, hcg⟩
  obtain ⟨⟨e, o, h, f⟩, hS, hout, fs', hfS, hoth, hcnt, hat, hac, hcg⟩ := hbody
  simp only at hout; subst hout
  refine ⟨h, fs', ?_, hfS, hcnt, hoth, hat, hac, hcg⟩
  rw [table_call hfind rfl hS]


/-- **数え直した空きの数は、表で FREE のデータ領域のブロックの数**: ファイルが持つブロックの表の欄が FREE でない
（`chains_valid?` が確かめるファイルの鎖は、終わりの印か次のブロックを指す）なら、`free_unclaimed_blocks` のあとの表で
FREE（0）のデータ領域のブロックの数は、どのファイルも持っていないブロックの数（`@free_blocks`）に等しい。 -/
theorem freeCount_eq_free_entries (d T : Nat) (cl : List Bool) (tb : List Int) (htl : tb.length = T) (hcl : cl.length = T)
    (hown : ∀ j, d ≤ j → j < T → cl[j]? = some true → tb[j]? ≠ some 0) :
    freeCount d cl T = ((List.range T).filter fun j => decide (d ≤ j) && (freedTo d cl tb T)[j]? == some 0).length := by
  unfold freeCount
  congr 1
  apply List.filter_congr
  intro j hj
  rw [List.mem_range] at hj
  have hjl : j < (freedTo d cl tb T).length := by rw [freedTo_length]; omega
  rw [List.getElem?_eq_getElem hjl, freedTo_getElem _ _ _ _ _ (by omega)]
  obtain ⟨bc, hbc⟩ : ∃ bc, cl[j]? = some bc := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  by_cases hdj : d ≤ j
  · cases bc with
    | false =>
      have hu : unclaimed d cl j = true := by simp [unclaimed, hbc]; omega
      simp [hu, hj, hdj]
    | true =>
      have hu : unclaimed d cl j = false := by simp [unclaimed, hbc]
      have hne := hown j hdj hj hbc
      rw [List.getElem?_eq_getElem (by omega)] at hne
      simp only [hu, Bool.false_eq_true, and_false, ↓reduceIte, hdj]
      simpa using hne
  · have hu : unclaimed d cl j = false := by simp [unclaimed]; omega
    simp [hu, hdj]

end SpinelSem.Specs.RubyosRubyfs
