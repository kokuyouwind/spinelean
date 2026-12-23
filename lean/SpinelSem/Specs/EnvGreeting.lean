import SpinelSem.InputLemmas
import SpinelSem.SpecSupport
import SpinelSem.StringLemmas
import SpinelSem.FromRuby.EnvGreeting

/-!
# tests/programs/env_greeting.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnvGreeting.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnvGreeting.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnvGreeting.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnvGreeting

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/env_greeting.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnvGreeting.program =
      { stdout := "Hello, world.\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- `greeting` が返す挨拶。 -/
def greet (name : String) (loud : Bool) : String :=
  if loud then s!"Hello, {name}!!!" else s!"Hello, {name}."

/-- `greeting(name, loud)` は挨拶を返し、状態を変えない。 -/
theorem greeting_call (name : String) (loud : Bool) (k : Nat) (c : Ctx) (st : St) :
    table [EnvGreeting.«greeting»] (k + 1) "greeting" [.str name, .bool loud] c st = (.ok (.str (greet name loud)), st) := by
  refine table_call_pure (m := EnvGreeting.«greeting») { st with env := [("name", .str name), ("loud", .bool loud)] } rfl rfl ?_ rfl
  rw [EnvGreeting.Code.«greeting_eq», EnvGreeting.Code.«greeting»]
  cases loud <;> simp [EnvGreeting.«greeting», greet, rubym, Env.lookup_cons, RubyM.ite_run, interp, Value.isObj, toString, String.append_assoc]

/-! ### 任意の入力で起動したとき -/

/-- 前提はない（どんな環境変数でもよい。このプログラムは引数と標準入力を読まない）。 -/
def InputOk (_m : IntMode) (_i : ProgramInput) : Prop :=
  True

/-- 環境変数から決まる、プログラム全体の出力: `GREET_NAME` の値（なければ `world`）への挨拶。`GREET_LOUD` があれば（空でも）`!!!` をつける。 -/
def inputOutput (_m : IntMode) (i : ProgramInput) : RunResult :=
  { stdout := greet ((envGet i.env "GREET_NAME").getD "world") (envGet i.env "GREET_LOUD").isSome ++ "\n", error := none }

theorem greet_putsLine (name : String) (loud : Bool) : (Value.str (greet name loud)).putsLine = greet name loud := by
  apply putsLine_str
  cases loud <;> simp [greet, toString, List.getLast?_cons, List.getLast?_append]

/-- **任意の入力での tests/programs/env_greeting.rb 全体の出力**。 -/
theorem program_output_input : ProgramOutputInput EnvGreeting.programWith InputOk inputOutput := by
  intro m i _
  refine program_output_of_top (D := 1) (ms := [EnvGreeting.«greeting»]) (fun k c st => ?_) ⟨1, fun k hk => ?_⟩ (by simp [inputOutput])
  · rw [EnvGreeting.programWith, denoteTop_defn _ _ _ _ (by decide +kernel)]; rfl
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [RunResult.adjust_of_safe (.inl (by
    simp [EnvGreeting.programWith, Program.hasHandler, TopStmt.hasHandler, MethodDef.hasHandler, EnvGreeting.«greeting», Expr.hasHandler,
      Expr.hasHandlerList]))]
  let c : Ctx := { mode := m, fuel := k + 1 }
  let S : St := { env := [], out := [], heap := [.hash (envTable i.env) .nil 0, .const "ENV" (.ref "Hash" 0)] }
  have hS : hashGet S.heap 0 = some (envTable i.env, .nil, 0) := rfl
  have h1 : denote (table [EnvGreeting.«greeting»] (k + 1)) (.send (.const "ENV") "fetch" [.str "GREET_NAME", .str "world"]) c S =
      (.ok (.str ((envGet i.env "GREET_NAME").getD "world")), S) := by
    rw [denote_const_hash (a := 0) (vs := [.str "GREET_NAME", .str "world"]) "fetch" rfl rfl, env_fetch_run hS]
    cases envGet i.env "GREET_NAME" <;> rfl
  have h2 : denote (table [EnvGreeting.«greeting»] (k + 1)) (.send (.const "ENV") "key?" [.str "GREET_LOUD"]) c S =
      (.ok (.bool (envGet i.env "GREET_LOUD").isSome), S) := by
    rw [denote_const_hash (a := 0) (vs := [.str "GREET_LOUD"]) "key?" rfl rfl, env_key_run hS]
  rw [show (EnvGreeting.programWith i).drop 1 = [.expr (.seq (.constSet "ENV" (.hash (envExprs .str i.env))) (.puts [.call "greeting"
      [.send (.const "ENV") "fetch" [.str "GREET_NAME", .str "world"], .send (.const "ENV") "key?" [.str "GREET_LOUD"]]]))] from rfl,
    denoteTop_expr, denote_envSet_seq _ _ rfl,
    show ({ env := [], out := [], heap := [] ++ [.hash (envTable i.env) .nil 0, .const "ENV" (.ref "Hash" ([] : Heap).length)] } : St) = S from rfl,
    denote_puts, denoteArgs_cons, denote_call, denoteArgs_cons, h1, bindO_ok, denoteArgs_cons, h2, bindO_ok, denoteArgs_nil, bindO_ok, bindO_ok,
    bindO_ok, greeting_call]
  simp [denoteArgs_nil, denoteTop, toRunResult, St.stdout, String.join, inputOutput, puts, Value.isObj, greet_putsLine, S]

/-- 入力なしと、差分テストで使う入力は、前提を満たす。 -/
theorem input_ok_examples (m : IntMode) : ∀ i ∈ ([{}, { env := [("LC_ALL", "C.UTF-8"), ("GREET_NAME", "Ruby")] }, { env := [("LC_ALL", "C.UTF-8"), ("GREET_LOUD", "1"), ("GREET_NAME", "ミク"), ("OTHER", "x")] }, { env := [("LC_ALL", "C.UTF-8"), ("GREET_NAME", ""), ("GREET_LOUD", "")] }] : List ProgramInput), InputOk m i :=
  fun _ _ => trivial

end SpinelSem.Specs.EnvGreeting
