# alias とグローバル変数

docs/decisions/2026-12-07-alias-gvar.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.AliasMethod.fact_call`**・**`factorial_call`** | CRuby モードで `fact(n)` と、`alias factorial fact` で写した `factorial(n)` は、どちらも n の階乗 `factSpec n` を返し、状態を変えない（`tests/programs/alias_method.rb`） |
| `Specs.AliasMethod.factorial_body`・`fact_body_call` | 読み替えた factorial の本体は fact の本体と同じ。その本体の呼び出しの仕様を、名前によらず1つにまとめた |
| **`Specs.GlobalVar.tick_call`** | `tick`（`$count += 1`）は、`$count` が n なら n + 1 を返し、`$count` の配列だけを n + 1 に書き換える（`tests/programs/global_var.rb`） |

## 主張の変更

変えていない（凍結した主張も、既存の補題も）。

## 意味論の範囲

変えていない（`Eval.lean` は無変更）。テストプログラム `alias_method.rb`・`alias_redefine.rb`・`global_var.rb` は CRuby・Spinel・意味論で一致する。
`spinel_bug_alias_redefined_recursion.rb`（トップレベルの alias のあとに元の名前を定義し直すと、写した本体の中の再帰が古い本体を呼ぶ。T32）は
Spinel のバグの回帰用。

## 信頼する基盤

`harness/ast.rb` に読み替えを2つ足した。

- `alias g f`・`alias_method :g, :f` → 同じ文の並びで前に書いた最後の `def f` の写しの `def g`（`AliasExpander`。Prism の木を読む前に置き換える）。
  前に `def f` がないもの、間の文の中で f を定義し直したもの、本体に `super`・`__method__` があるものは読まない
- グローバル変数 `$g` → 隠れた定数 `$g` の要素1つの配列の 0 番目（`$g[0]`・`$g[0] = v`。複合代入・`||=`・`&&=` も）。配列は最初のトップレベルの
  式の文の中で `[nil]` で作る。読み替えている Ruby の `global_variables` にある名前（`$stdout`・`$0`・`$~` など）は読まない
