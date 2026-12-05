import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FloatTallyGroup
import SpinelSem.TallyGroupLemmas

/-!
# tests/programs/float_tally_group.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FloatTallyGroup.Code.<メソッド名>`）と、
それが評価器と一致すること（`FloatTallyGroup.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FloatTallyGroup.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FloatTallyGroup

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/float_tally_group.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FloatTallyGroup.program =
      { stdout := "{1.5 => 2, -0.0 => 3, 2.0 => 1}\n{0.0 => 2, NaN => 1}\n{}\n{3 => 2, 3.0 => 1}\n{-0.0 => [-0.0, 0.0], 1.0 => [1.0, 1.0]}\n{NaN => [NaN], 2.5 => [2.5]}\n{0.0 => [1.5, -2.0, 3.0, -0.5]}\n{-0.0 => [-1.0, 2.0], NaN => [NaN]}\n{1.0 => [1.2, 1.9], 2.0 => [2.5, 2.0], -1.0 => [-0.5]}\n2\n[0.0]\n1\n[-3.0, 4.0]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階94: Float のキーの `tally`・`group_by`

`tally`・`group_by` は作業用の Hash に要素を集めるので、キーは `eql?` で比べる（-0.0 と 0.0 は同じキーで、表に残るのは先に出たほう。
NaN は多くても1つ。docs/decisions/2026-12-05-float-tally-group-by.md）。

- `count_f(xs)`（`xs.tally`）: 組 `tallyEql xs` の新しい Hash（`arr_tally_eql_call`）。回数の合計は要素の数
- `group_f(xs)`（`xs.group_by { |x| x }`）: 新しい Hash と、キーごとの値の配列（`groupHeap`。`arr_group_by_eql_call`）
-/

/-- float_tally_group.rb のメソッド表。 -/
def ftgMs : Methods := [FloatTallyGroup.«count_f», FloatTallyGroup.«group_f», FloatTallyGroup.«group_zero»,
  FloatTallyGroup.«group_floor»]

theorem ftgMs_tally : NoDef ftgMs "Array#tally" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩
theorem ftgMs_group_by : NoDef ftgMs "Array#group_by&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`count_f` の仕様**: 要素がどれも Hash のキーにできる種類の値（`hashKeyLike`）で NaN が多くても1つの配列 `xs` について、
`count_f(xs)`（`xs.tally`）は、`eql?` ではじめて出た要素と `eql?` で同じ要素の数の組 `tallyEql xs`・既定値 nil の新しい Hash を
ヒープの末尾に置いて返す。表のキーは `eql?` でどれも違い、回数の合計は `xs` の長さ。数え上げの途中の値が整数のモードに収まること
を前提にする。 -/
theorem count_f_call (k b : Nat) (xs : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hkey : ∀ x ∈ xs, hashKeyLike x = true) (hnan : xs.countP isNaNKey ≤ 1)
    (hfit : ∀ i, i ≤ xs.length → Fits c.mode (i : Int)) :
    table ftgMs (k + 2) "count_f" [.ref "Array" b] c st =
      (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ [.hash (tallyEql xs) .nil 0] }) ∧
      ((tallyEql xs).map (fun p => keyNorm p.1)).Nodup ∧
      ((uniqByL keyNorm xs).map (fun y => keyCnt xs (keyNorm y))).sum = xs.length := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  have hcall := arr_tally_eql_call (ms := ftgMs) (k := k) (b := b) (xs := xs) (c := c) (st := S)
    ftgMs_tally ha hfuel hkey hnan hfit
  have hfb : enumFallback "Array" "tally" false = true := by decide
  have hb : denote (table ftgMs (k + 1)) FloatTallyGroup.«count_f».body c
      { st with env := ["xs"].zip [Value.ref "Array" b] } =
      (.ok (.ref "Hash" st.heap.length), { S with heap := st.heap ++ [.hash (tallyEql xs) .nil 0] }) := by
    rw [FloatTallyGroup.Code.«count_f_eq»]
    simp only [FloatTallyGroup.Code.«count_f», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, methodKey]
    simpa [methodKey, S] using hcall
  refine ⟨?_, tallyEql_keys_nodup xs, tallyEql_sum xs⟩
  rw [table_call (m := FloatTallyGroup.«count_f») rfl rfl hb]

/-- `{ |x| x }` のブロック: 値を渡すと、状態を変えずにその値を返す。 -/
theorem id_block (E : Env) (F : List Env) (v : Value) (s : St) (c : Ctx)
    (hx : List.lookup "x" E = none) (hs : s.frames = E :: F) :
    yieldBlkO ["x"] ["x"] ((do var "x") c) [v] s = (.ok v, s) := by
  rw [yieldBlkO_cons hs]
  simp [bindParams, yieldArgs_one, RubyM.bind_run, bindO_ok, var_run, Env.lookup_set_self, liftE, retToO, handleO, excO,
    restore_set_of_none hx]
  rw [← hs]

/-- **`group_f` の仕様**: 要素がどれも Hash のキーにできる種類の値で NaN が多くても1つの配列 `xs` について、`group_f(xs)`
（`xs.group_by { |x| x }`）は、ヒープの末尾に新しい Hash を置いて返し、その後ろにキーがはじめて出た順の値の配列を置く
（`groupHeap`）。Hash のキーは `uniqByL keyNorm xs`（-0.0 と 0.0 は同じキーで、先に出たほう）で、値の配列の中身は `eql?` で
そのキーと同じ要素を元の順に並べた列。出力は変えない。 -/
theorem group_f_call (k b : Nat) (xs : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hkey : ∀ x ∈ xs, hashKeyLike x = true) (hnan : xs.countP isNaNKey ≤ 1) :
    table ftgMs (k + 2) "group_f" [.ref "Array" b] c st =
      (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ groupHeap st.heap.length xs xs }) := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  let c' : Ctx := { c with blk := some (yieldBlkO ["x"] ["x"] ((do var "x") c)) }
  have hcall := arr_group_by_eql_call (ms := ftgMs) (k := k) (b := b) (xs := xs) (c := c')
    (st := { S with frames := S.env :: S.frames }) (q := id) ftgMs_group_by rfl ha (by simpa using hfuel)
    (fun x _ s hs => id_block S.env S.frames x s c rfl hs) hkey (by simpa using hnan)
  rw [List.map_id] at hcall
  have hfb : enumFallback "Array" "group_by" true = true := by decide
  have hb : denote (table ftgMs (k + 1)) FloatTallyGroup.«group_f».body c
      { st with env := ["xs"].zip [Value.ref "Array" b] } =
      (.ok (.ref "Hash" st.heap.length), { S with heap := st.heap ++ groupHeap st.heap.length xs xs }) := by
    rw [FloatTallyGroup.Code.«group_f_eq»]
    simp only [FloatTallyGroup.Code.«group_f», RubyM.bind_run, var_run, bindO_ok]
    simp [sendBlock, blockDispatchO, hfb, Env.lookup]
    simp only [blockM]
    rw [callBlockO_ok (inv := fun s => table ftgMs (k + 1) (blockName (methodKey "Array" "group_by")) [.ref "Array" b] c' s)
      (st := S) hcall rfl]
  rw [table_call (m := FloatTallyGroup.«group_f») (f := "group_f") (k := k + 1) rfl rfl hb]

end SpinelSem.Specs.FloatTallyGroup
