import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FloatHashKeys
import SpinelSem.ShiftUniqLemmas

/-!
# tests/programs/float_hash_keys.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FloatHashKeys.Code.<メソッド名>`）と、
それが評価器と一致すること（`FloatHashKeys.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FloatHashKeys.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FloatHashKeys

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/float_hash_keys.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FloatHashKeys.program =
      { stdout := "[0.0, 1.5]\n[-0.0, 2.5]\n[1.0, NaN, -0.0]\n{0.0 => 3, 2.0 => 1}\n{NaN => 1, 1.0 => 2}\n\"zero\"\n\"zero\"\ntrue\n\"zero\"\n{0.0 => \"neg\", 1.5 => \"x\"}\n\"neg\"\n{1.5 => \"x\"}\n{-0.0 => 2}\nfalse\nnil\n{-0.0 => 2, NaN => 7}\n2\n[-0.0, NaN]\ntrue\ntrue\nfalse\n[1.0, 2.0]\n[NaN]\n[1.0]\n{-0.0 => [-0.0, -0.0], 3 => [3]}\n[1.5]\n{-0.0 => :b}\nkey not found: -0.0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階89: -0.0 と NaN を Hash のキーにする

CRuby の Hash はキーを `eql?` で比べる。`0.0.eql?(-0.0)` は真なので -0.0 と 0.0 は同じキー（表に残るのは先に入れたほう）で、
NaN は同じオブジェクトどうしだけが等しい。意味論はキーを `keyNorm`（-0.0 を 0.0 にそろえる）で比べ、NaN どうしを比べる場面は
対象外にする（docs/decisions/2026-12-05-float-hash-keys.md）。

- `dedup_f(xs)`（`xs.uniq`）: `eql?` ではじめて出た要素だけを残した列 `uniqByL keyNorm xs`（NaN は多くても1つ）
- `look(h, k)`（`h[k]`）: `eql?` で等しいキーの値（`hashLookup`）。`look(h, -0.0)` と `look(h, 0.0)` はいつも同じ（`look_neg_zero`）
- `drop_f(xs, ys)`（`xs - ys`）: `ys` のどれとも `eql?` で等しくない `xs` の要素
-/

/-- float_hash_keys.rb のメソッド表。 -/
def fhkMs : Methods := [FloatHashKeys.«dedup_f», FloatHashKeys.«count_f», FloatHashKeys.«look», FloatHashKeys.«drop_f»]

theorem fhkMs_uniq : NoDef fhkMs "Array#uniq" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`dedup_f` の仕様**: 要素がどれも Hash のキーにできる種類の値（`hashKeyLike`）で NaN が多くても1つの配列 `xs` について、
`dedup_f(xs)`（`xs.uniq`）は、前から見て `eql?` ではじめて出た要素だけを残した列 `uniqByL keyNorm xs` の新しい配列を返す。
その列には `eql?` で等しい要素が2度出ず、元のどの要素にも `eql?` で等しい要素が結果にある。 -/
theorem dedup_f_call (k b : Nat) (xs : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap b = some xs) (hfuel : xs.length < c.fuel)
    (hkey : ∀ x ∈ xs, hashKeyLike x = true) (hnan : xs.countP isNaNKey ≤ 1) :
    ∃ t a, table fhkMs (k + 2) "dedup_f" [.ref "Array" b] c st =
      (.ok (.ref "Array" a), { st with heap := st.heap ++ t }) ∧
      arrGet (st.heap ++ t) a = some (uniqByL keyNorm xs) ∧ ((uniqByL keyNorm xs).map keyNorm).Nodup ∧
      ∀ x ∈ xs, ∃ y ∈ uniqByL keyNorm xs, keyNorm y = keyNorm x := by
  let S : St := { st with env := [("xs", .ref "Array" b)] }
  obtain ⟨t, a, hcall, hag⟩ := arr_uniq_eql_call (ms := fhkMs) (k := k) (b := b) (xs := xs) (c := c) (st := S)
    fhkMs_uniq ha hfuel hkey hnan
  have hfb : enumFallback "Array" "uniq" false = true := by decide
  have hb : denote (table fhkMs (k + 1)) FloatHashKeys.«dedup_f».body c
      { st with env := ["xs"].zip [Value.ref "Array" b] } = (.ok (.ref "Array" a), { S with heap := st.heap ++ t }) := by
    rw [FloatHashKeys.Code.«dedup_f_eq»]
    simp only [FloatHashKeys.Code.«dedup_f», RubyM.bind_run, var_run, bindO_ok]
    simp [dispatch, dispatchO, hfb, Env.lookup, methodKey]
    simpa [methodKey, S] using hcall
  refine ⟨t, a, ?_, hag, uniqByL_keys_nodup keyNorm xs, uniqByL_covers keyNorm xs⟩
  rw [table_call (m := FloatHashKeys.«dedup_f») rfl rfl hb]

/-- **`look` の仕様**: 番地 `a` の Hash（組 `es`、既定値 `d`）と、その表で探してよいキー `key`（`hashKeyIn`: NaN なら表に NaN の
キーがないこと）について、`look(h, key)`（`h[key]`）は `eql?` で等しいキーの値（なければ既定値）を返し、状態を変えない。 -/
theorem look_call (k a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (key : Value) (c : Ctx) (st : St)
    (hg : hashGet st.heap a = some (es, d, n)) (hk : hashKeyIn es key = true) :
    table fhkMs (k + 1) "look" [.ref "Hash" a, key] c st = (.ok ((hashLookup es key).getD d), st) := by
  refine table_call_pure (m := FloatHashKeys.«look») { st with env := [("h", .ref "Hash" a), ("k", key)] }
    (by with_unfolding_all rfl) rfl ?_ rfl rfl
  rw [FloatHashKeys.Code.«look_eq»]
  have hp : FloatHashKeys.«look».params = ["h", "k"] := rfl
  simp only [FloatHashKeys.Code.«look», hp]
  simp [rubym, var_run, Env.lookup_cons, List.zip, dispatch_hash]
  exact hash_get (st := { st with env := [("h", .ref "Hash" a), ("k", key)] }) hg hk

/-- -0.0（`Float.Model` の負のゼロ）。 -/
def negZero : Float.Model := Float.Model.pack (.zero .negative)

theorem keyNorm_negZero : keyNorm (.float negZero) = keyNorm (.float posZero) := by decide

/-- **`look(h, -0.0)` と `look(h, 0.0)` は同じ**: どの Hash でも、-0.0 で探した結果と 0.0 で探した結果は同じ（`eql?` で等しい）。 -/
theorem look_neg_zero (k a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (c : Ctx) (st : St)
    (hg : hashGet st.heap a = some (es, d, n)) :
    table fhkMs (k + 1) "look" [.ref "Hash" a, .float negZero] c st =
      table fhkMs (k + 1) "look" [.ref "Hash" a, .float posZero] c st := by
  have h1 : isNaNKey (.float negZero) = false := by decide
  have h2 : isNaNKey (.float posZero) = false := by decide
  rw [look_call k a es d n _ c st hg (by simp [hashKeyIn, hashKeyLike, h1]),
    look_call k a es d n _ c st hg (by simp [hashKeyIn, hashKeyLike, h2]), hashLookup, hashLookup, keyNorm_negZero]

/-- **`drop_f` の仕様**: 要素がどれも `eqlLike` の配列 `xs`（番地 `a`）と `ys`（番地 `b`）について、両辺に NaN があるのでなければ、
`drop_f(xs, ys)`（`xs - ys`）は、`ys` のどれとも `eql?` で等しくない（`keyNorm` でそろえて違う）`xs` の要素を順に並べた新しい配列を
ヒープの末尾に作って返す。 -/
theorem drop_f_call (k a b : Nat) (xs ys : List Value) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some xs) (hb : arrGet st.heap b = some ys)
    (hx : xs.all eqlLike = true) (hy : ys.all eqlLike = true) (hnan : (xs.any isNaNKey && ys.any isNaNKey) = false) :
    table fhkMs (k + 1) "drop_f" [.ref "Array" a, .ref "Array" b] c st =
      (.ok (.ref "Array" st.heap.length),
        { st with heap := st.heap ++ [.arr (xs.filter (fun x => !(ys.map keyNorm).contains (keyNorm x)))] }) := by
  let S : St := { st with env := [("xs", .ref "Array" a), ("ys", .ref "Array" b)] }
  have hd := arr_diff_eql_run (mode := c.mode) (st := S) ha hb hx hy hnan
  have hbody : denote (table fhkMs k) FloatHashKeys.«drop_f».body c
      { st with env := ["xs", "ys"].zip [Value.ref "Array" a, Value.ref "Array" b] } =
      (.ok (.ref "Array" st.heap.length),
        { S with heap := st.heap ++ [.arr (xs.filter (fun x => !(ys.map keyNorm).contains (keyNorm x)))] }) := by
    rw [FloatHashKeys.Code.«drop_f_eq»]
    simp only [FloatHashKeys.Code.«drop_f», RubyM.bind_run, var_run, bindO_ok]
    simp [Env.lookup, List.lookup, binop]
    simpa [S, allocO] using hd
  rw [table_call (m := FloatHashKeys.«drop_f») rfl rfl hbody]

end SpinelSem.Specs.FloatHashKeys
