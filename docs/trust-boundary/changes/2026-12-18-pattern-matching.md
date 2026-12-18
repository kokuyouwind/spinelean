# パターンマッチ case/in・in・=>

docs/decisions/2026-12-18-pattern-matching.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`area_circle`**・**`area_rect`**・**`area_int`** | `area(shape)`（`case shape in [:circle, r] ... in [:rect, w, h] ... else 0 end`）の仕様（Specs/PatternArea.lean、tests/programs/pattern_area.rb） |
| `arr_deconstruct_run`・`arr_length_run`・`isAVH_arr_array` ほか・`dispatch_sym_eqq`・`table_call_pure_of` | パターンマッチの読み替えを開くための補題（PatternMatchLemmas.lean）。`table_call_pure_of` は `table_call_pure` の呼び出し後の状態を存在で受ける形 |
| **`program_output`** | tests/programs/pattern_area.rb 全体の出力（生成部分） |

## 主張の変更

変えていない（凍結した主張・既存の補題とも）。

## 意味論の範囲

- 例外クラス `NoMatchingPatternError`（`StandardError` の下）と `NoMatchingPatternKeyError`（その下）を `excParent` に足した
- `String#===`・`eql?` に Array・Hash・Range を渡すと false（前は意味論の対象外）。Integer・Float・String の Range の `===`
  （`cover?`・`include?`・`member?`）に Array・Hash を渡すと false（前は対象外）。どちらも CRuby は `<=>`・`to_str` が
  使えずに false で、Array・Hash はそれらを書き換えられない
- テストプログラム tests/programs/pattern_match.rb・pattern_match_spinel_bugs.rb（Spinel のバグの下書き
  reports/2026-12-18-pattern-matching.md）・pattern_area.rb

## 信頼する基盤

`spinel-sem lean-src`（lean/SpinelRun.lean）の `seq` の書き出しを、どの部分も1行に収まるときは `(do let _ ← a; b)` の1行にした。
複数行の `(do …)` のあとに引数が続くと Lean の字下げの規則で読めなかったため。文はどれも一度だけ書き出す
（1行に収まらなかったときに書き出し直すと入れ子の深さに対して指数的になる）。これで FromRuby の生成物の4つ（DoWhileValue・
EnumerableDefs・ParenSeqValue・RegexpMoreSpecs）の書き方が変わる（意味は同じで、`ruby-lean` が生成し直した結果と照合する）。


`harness/ast_pattern.rb`（`harness/ast.rb` が読み込む）が、`case/in`・`式 in パターン`・`式 => パターン` を、CRuby がパターンを
コンパイルする手順に沿って既存の式（`if`・`&&`・`||`・代入・メソッドの呼び出し・`while`・`raise`）に読み替える。
`respond_to?(:deconstruct)`・`respond_to?(:deconstruct_keys)` は、そのメソッドを持つ組み込みのクラス（Array・MatchData、
Hash・MatchData・Time）とこのファイルで定義したクラス・モジュールを並べた `is_a?` で調べる。
パターンが1つだけの形の例外のメッセージ（合わなかった理由）も読み替えが組み立てる。
