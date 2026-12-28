import SpinelSem.RubyM

/-!
# 起動したときの外の入力（docs/decisions/2026-12-23-stdin-env.md）

標準入力か `ENV` か環境の時差か乱数か時計かオブジェクトの番地を使うプログラムの AST は、`ProgramInput` を受け取る関数 `programWith i` になる（`spinel-sem lean-src` が作る）。最初の文の
先頭で、定数 `ARGV` に引数の配列、`STDIN` にまだ読んでいない行の配列、`ENV` に環境変数の Hash、`$%zone` に環境の時差、`$%random` に乱数を作る整数の配列、
`$%clock` に時計を読んだ値の配列、`$%ruby` に処理系を知らせる文字列の配列、`$%address` に番地の決め方の配列を代入する（使うものだけ）。
Ruby の側の同じ形は `harness/program_input.rb`。
-/

namespace SpinelSem

/-- 起動したときの外の入力。`args` は引数の列、`stdin` は標準入力の全体、`env` は環境変数の名前と値の列、
`zone` は環境の時差（UTC からの秒の差。プログラムの間ずっと同じとする。docs/decisions/2026-12-25-time-zone-input.md）、
`random` は乱数を作る整数の列（先頭から取り出す。docs/decisions/2026-12-25-random-input.md）、
`clock` は時計を読むたびに先頭から取り出すナノ秒の列（docs/decisions/2026-12-25-current-time-input.md）、
`ruby` は `RUBY_ENGINE`・`RUBY_VERSION` などの、動かす処理系を知らせる文字列の列（docs/decisions/2026-12-27-core-calls.md）、
`address` は `obj.to_s` などに出る番地の決め方 `[b, k]`（ヒープの `a` 番目のオブジェクトの番地が `b + k * a`。
docs/decisions/2026-12-28-object-methods.md）。 -/
structure ProgramInput where
  args : List String := []
  stdin : String := ""
  env : List (String × String) := []
  zone : Int := 0
  random : List Nat := []
  clock : List Nat := []
  ruby : List String := []
  address : List Int := []

/-- 標準入力の行の列。行は改行を含み、最後の行だけは改行がないことがある。つなぐと元に戻る（`inputLines_flatten`）。 -/
def inputLines (s : String) : List String := (charsLines s.toList).map String.ofList

/-- 環境変数の Hash を作る式の並び（既定値 nil、名前、値、…）。値の式は `value` が作る。 -/
def envExprs (value : String → Expr) (env : List (String × String)) : List Expr :=
  .nil :: env.flatMap fun p => [.str p.1, value p.2]

end SpinelSem
