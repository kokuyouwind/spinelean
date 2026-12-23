import SpinelSem.ArgvLemmas
import SpinelSem.BuiltinLemmas
import SpinelSem.HashLemmas
import SpinelSem.Input
import SpinelSem.ShiftUniqLemmas
import SpinelSem.StrEditLemmas

/-!
# 任意の標準入力・環境変数で起動したプログラムの補題（docs/decisions/2026-12-23-stdin-env.md）

標準入力か `ENV` を使うプログラムの AST は、外の入力を受け取る関数 `programWith i` で、最初の文の先頭で定数 `ARGV`・`STDIN`・`ENV` に
引数の配列・標準入力の行の配列・環境変数の Hash を代入する。`ARGV` だけの補題は `ArgvLemmas.lean`。

- `ProgramOutputInput`: 任意の入力での全体の出力の主張の形
- `denote_strsSet_seq`: 文字列の配列（`ARGV`・`STDIN`）を置く式。`denote_envSet_seq`: `ENV` を置く式
- `denote_const_arr`・`denote_const_hash`: `STDIN.shift` や `ENV.fetch(k, d)` など、配列・Hash を指す定数の組み込みのメソッドの呼び出し
- `inputLines_flatten`・`inputLines_ends`・`inputLines_ne`: 行の列をつなぐと標準入力に戻り、最後の行のほかは改行で終わり、どの行も空でない
- `envGet`: 名前で探した環境変数の値。`env_get_run`・`env_key_run`・`env_fetch_run`: `ENV[k]`・`ENV.key?(k)`・`ENV.fetch(k, d)` はそれを読む
-/

namespace SpinelSem

/-- **任意の入力での全体の出力**: 前提 `ok` を満たすどんな入力 `i` で起動しても、プログラム全体の結果は `out m i`。 -/
def ProgramOutputInput (p : ProgramInput → Program) (ok : IntMode → ProgramInput → Prop) (out : IntMode → ProgramInput → RunResult) : Prop :=
  ∀ m i, ok m i → ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel (p i) = out m i

/-! ## 入力を置く文 -/

section Run
variable {call : Callee} {c : Ctx} {st : St}

/-- 最初の文 `x = [...]; e`（`x` は `ARGV` か `STDIN`）は、ヒープの末尾に文字列の配列と定数 `x` を足した状態で `e` を実行する。 -/
theorem denote_strsSet_seq (x : String) (ss : List String) (e : Expr) (h : constGet st.heap x = none) :
    denote call (.seq (.constSet x (.arr (ss.map .str))) e) c st =
      denote call e c { st with heap := st.heap ++ [.arr (ss.map .str), .const x (.ref "Array" st.heap.length)] } := by
  rw [denote_seq, denote_constSet, denote_arr, denoteArgs_strs]
  simp [allocO, constSetO, constGet_append, h, constGet]

/-- 定数の参照。 -/
theorem denote_const_of {x : String} {v : Value} (h : constGet st.heap x = some v) : denote call (.const x) c st = (.ok v, st) := by
  rw [denote_const, constO, h]

/-- 配列を指す定数の、引数のない組み込みのメソッドの呼び出し（`STDIN.shift` など）。 -/
theorem denote_const_arr {x : String} {a : Nat} (f : String) [EnumBuiltin "Array" f false] (h : constGet st.heap x = some (.ref "Array" a)) :
    denote call (.send (.const x) f []) c st = arraySendO c.mode a f [] st := by
  rw [denote_send, denote_const_of h, bindO_ok, denoteArgs_nil, bindO_ok]
  exact dispatch_array call a f []

/-- Hash を指す定数の組み込みのメソッドの呼び出し（`ENV.fetch(k, d)` など）。引数は状態を変えない式。 -/
theorem denote_const_hash {x : String} {a : Nat} (f : String) {es : List Expr} {vs : List Value} [EnumBuiltin "Hash" f false]
    (h : constGet st.heap x = some (.ref "Hash" a)) (he : denoteArgs call es c st = (.ok vs, st)) :
    denote call (.send (.const x) f es) c st = hashSendO a f vs st := by
  rw [denote_send, denote_const_of h, bindO_ok, he, bindO_ok]
  exact dispatch_hash call a f vs

end Run

/-! ## 標準入力の行 -/

/-- 行をつなぐと、標準入力の全体に戻る。 -/
theorem inputLines_flatten (s : String) : String.join (inputLines s) = s := by
  rw [← String.toList_inj, String.toList_join]
  simp [inputLines, List.flatMap_map, List.flatMap_id', charsLines_flatten]

/-- 最後の行のほかは、改行で終わる。 -/
theorem inputLines_ends (s : String) : ∀ l ∈ (inputLines s).dropLast, l.toList.getLast? = some '\n' := by
  intro l hl
  rw [inputLines, ← List.map_dropLast] at hl
  obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hl
  simpa using charsLines_ends s.toList cs hcs

/-- どの行も空でない。 -/
theorem inputLines_ne (s : String) : ∀ l ∈ inputLines s, l.toList ≠ [] := by
  have h : ∀ cs : List Char, ∀ l ∈ charsLines cs, l ≠ [] := by
    intro cs
    induction cs with
    | nil => simp [charsLines]
    | cons c cs ih =>
      intro l hl
      simp only [charsLines] at hl
      split at hl
      · rcases List.mem_cons.1 hl with rfl | hl
        · simp
        · exact ih l hl
      · split at hl
        · next p ps hp =>
          rcases List.mem_cons.1 hl with rfl | hl
          · simp
          · exact ih l (by simp [hp, hl])
        · simp at hl; simp [hl]
  intro l hl
  obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hl
  simpa using h s.toList cs hcs

/-! ## 環境変数 -/

/-- 名前 `k` の環境変数の値。なければ none（同じ名前が2度あれば後のもの。OS が渡す環境変数の名前は1度ずつ）。 -/
def envGet (env : List (String × String)) (k : String) : Option String := env.reverse.lookup k

/-- 環境変数の Hash の組。 -/
def envTable (env : List (String × String)) : List (Value × Value) :=
  (env.map fun p => (Value.str p.1, Value.str p.2)).foldl (fun es p => hashInsert es p.1 p.2) []

theorem lookup_hashInsert_str (es : List (Value × Value)) (k k' : String) (v : Value) :
    (hashInsert es (.str k) v).lookup (.str k') = if k' = k then some v else es.lookup (.str k') := by
  rw [hashInsert_of_agrees (keyAgrees_rigid es (by simp))]
  split
  · next h =>
    induction es with
    | nil => simp at h
    | cons p es ih =>
      obtain ⟨x, w⟩ := p
      by_cases hx : x = .str k
      · subst hx
        by_cases hk : k' = k
        · subst hk; simp
        · have hne : (Value.str k' == Value.str k) = false := by simp [hk]
          simp only [List.map_cons, ite_true, List.lookup, hne, hk, ite_false]
          clear h ih
          induction es with
          | nil => rfl
          | cons q es ih2 =>
            obtain ⟨y, u⟩ := q
            by_cases hy : y = .str k
            · subst hy; simpa [List.lookup, hne] using ih2
            · by_cases hy2 : y = .str k'
              · subst hy2; simp [List.lookup, hk]
              · have : (Value.str k' == y) = false := by simp [Ne.symm hy2]
                simpa [List.lookup, hy, this] using ih2
      · have hxk : (Value.str k == x) = false := by simp [Ne.symm hx]
        have h' : (es.lookup (.str k)).isSome := by simpa [List.lookup, hxk] using h
        by_cases hy2 : x = .str k'
        · subst hy2
          have hk : k' ≠ k := fun e => hx (by rw [e])
          simp [List.lookup, hk]
        · have : (Value.str k' == x) = false := by simp [Ne.symm hy2]
          simpa [List.lookup, hx, this] using ih h'
  · next h =>
    rw [List.lookup_append]
    by_cases hk : k' = k
    · subst hk
      simp only [Option.not_isSome_iff_eq_none] at h
      simp [h]
    · have hne : (Value.str k' == Value.str k) = false := by simp [hk]
      simp [List.lookup, hne, hk]

/-- 環境変数の Hash を名前で探すと、`envGet` の値。 -/
theorem envTable_lookup (env : List (String × String)) (k : String) : (envTable env).lookup (.str k) = (envGet env k).map .str := by
  suffices h : ∀ (env : List (String × String)) (es : List (Value × Value)),
      ((env.map fun p => (Value.str p.1, Value.str p.2)).foldl (fun es p => hashInsert es p.1 p.2) es).lookup (.str k) =
        ((envGet env k).map .str).or (es.lookup (.str k)) by
    simpa [envTable] using h env []
  intro env
  induction env with
  | nil => intro es; simp [envGet]
  | cons p env ih =>
    intro es
    obtain ⟨x, v⟩ := p
    rw [List.map_cons, List.foldl_cons, ih, lookup_hashInsert_str]
    simp only [envGet, List.reverse_cons, List.lookup_append]
    cases env.reverse.lookup k with
    | some w => simp
    | none =>
      by_cases hk : k = x
      · subst hk; simp
      · have : (k == x) = false := by simp [hk]
        simp [List.lookup, this, hk]

section Env
variable {call : Callee} {c : Ctx} {st : St}

theorem denoteArgs_envExprs (env : List (String × String)) :
    denoteArgs call (envExprs .str env) c st = (.ok (.nil :: env.flatMap fun p => [.str p.1, .str p.2]), st) := by
  have h : ∀ env : List (String × String), denoteArgs call (env.flatMap fun p => [.str p.1, .str p.2]) c st =
      (.ok (env.flatMap fun p => [Value.str p.1, Value.str p.2]), st) := by
    intro env
    induction env with
    | nil => rfl
    | cons p env ih => simp [denoteArgs_cons, denote_str, evalStr, liftE_ok, bindO_ok, ih]
  rw [envExprs, denoteArgs_cons, denote_nil, bindO_ok, h env]
  rfl

/-- 最初の文 `ENV = {...}; e` は、ヒープの末尾に環境変数の Hash と定数 `ENV` を足した状態で `e` を実行する。 -/
theorem denote_envSet_seq (env : List (String × String)) (e : Expr) (h : constGet st.heap "ENV" = none) :
    denote call (.seq (.constSet "ENV" (.hash (envExprs .str env))) e) c st =
      denote call e c { st with heap := st.heap ++ [.hash (envTable env) .nil 0, .const "ENV" (.ref "Hash" st.heap.length)] } := by
  have hp : hashPairs (env.flatMap fun p => [Value.str p.1, Value.str p.2]) = some (env.map fun p => (Value.str p.1, Value.str p.2)) := by
    induction env with
    | nil => rfl
    | cons p env ih => simp [hashPairs, ih]
  have hk : hashLitKeysOk (env.map fun p => (Value.str p.1, Value.str p.2)) = true := by
    simp [hashLitKeysOk, hashKeyLike, hashKeyOk, isNaNKey, List.countP_eq_zero.2, List.countP_map, Function.comp_def]
  rw [denote_seq, denote_constSet, denote_hash, denoteArgs_envExprs]
  simp [hashLitO, hp, hk, allocO, constSetO, constGet_append, h, constGet, envTable]

variable {a : Nat} {env : List (String × String)}

/-- `ENV[k]`: 値か nil。 -/
theorem env_get_run (h : hashGet st.heap a = some (envTable env, .nil, 0)) (k : String) :
    hashSendO a "[]" [.str k] st = (.ok (((envGet env k).map .str).getD .nil), st) := by
  rw [hash_get h rfl, hashLookup_str, envTable_lookup]

/-- `ENV.key?(k)`: 名前があるか。 -/
theorem env_key_run (h : hashGet st.heap a = some (envTable env, .nil, 0)) (k : String) :
    hashSendO a "key?" [.str k] st = (.ok (.bool (envGet env k).isSome), st) := by
  rw [hash_key h rfl, hashLookup_str, envTable_lookup, Option.isSome_map]

/-- `ENV.fetch(k, d)`: 値か、なければ `d`。 -/
theorem env_fetch_run (h : hashGet st.heap a = some (envTable env, .nil, 0)) (k : String) (d : Value) :
    hashSendO a "fetch" [.str k, d] st = (.ok (((envGet env k).map .str).getD d), st) := by
  have := envTable_lookup env k
  simp [hashSendO, h, this]

end Env

/-! ## 入力の列は `rescue`・`while` を含まない（`simp` が使う） -/

@[simp] theorem hasHandlerList_envExprs (env : List (String × String)) : Expr.hasHandlerList (envExprs .str env) = false := by
  suffices h : Expr.hasHandlerList (env.flatMap fun p => [.str p.1, .str p.2]) = false by simp [envExprs, Expr.hasHandlerList, Expr.hasHandler, h]
  induction env with
  | nil => rfl
  | cons p env ih => simp [Expr.hasHandlerList, Expr.hasHandler, ih]

@[simp] theorem hasWhileList_envExprs (env : List (String × String)) : Expr.hasWhileList (envExprs .str env) = false := by
  suffices h : Expr.hasWhileList (env.flatMap fun p => [.str p.1, .str p.2]) = false by simp [envExprs, Expr.hasWhileList, Expr.hasWhile, h]
  induction env with
  | nil => rfl
  | cons p env ih => simp [Expr.hasWhileList, Expr.hasWhile, ih]

end SpinelSem
