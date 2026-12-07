# 組み込みのメソッドが返す新しい String を書き換えられるようにする

docs/decisions/2026-12-08-fresh-results.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`freshO_split`**・**`freshO_chars`** | `%fresh` の `split(t)`・`chars` は、要素をそれぞれ書き換えできる新しい String にした配列（`allocStrsO`。FreshResultLemmas） |
| `allocStrsO_eq` | `allocStrsO` はヒープの末尾に要素の String を置き、その後に配列を置く（同） |
| **`freshO_int_to_s`** | `%fresh` の `n.to_s` は中身が `toString n` の書き換えできる新しい String（同） |
| **`freshO_str_fresh`** | `strFreshNames` のメソッドは、組み込みのメソッドの結果の String を書き換えできる新しい String にする（同） |
| `strRefSendO_fresh_to_s` | 書き換えできる String の `%fresh("to_s")` は自分（同） |
| `Specs.FreshResults.program_output` | `tests/programs/fresh_results.rb` 全体の出力（生成） |

## 主張の変更

凍結した主張は変えていない。`primSendO_congr`・`primSendO_eventually`・`strRefSendO_congr`・`strRefSendO_eventually`（DenoteProof）と
`dispatchO_of_userTarget`（SpecSupport）は、場合が増えたので証明だけ直した。

凍結していない補題の主張を2つ変えた（前提を足したので弱める変更。どちらも既定値で自動で示すので、使う側は変えていない）:

| 補題 | 変更 | 理由 |
| --- | --- | --- |
| `dispatchO_int_open`（Eval） | 前提 `hfr : (f = "%fresh") = False := by simp` を足した | Integer の値への `%fresh` は開いたクラスのメソッドでなく `freshCallO` に分かれる |
| `dispatch_int_open`（RubyMLemmas） | 同じ前提を足した | 上を使うため |

## 意味論の範囲

- 内部のメソッド `%fresh`（`freshO`・`freshCallO`）: Integer・Float・String の値（`primSendO`）と書き換えできる String（`strRefSendO`）で、
  組み込みのメソッドを呼び、`strFreshNames`（`upcase`・`downcase`・`reverse`・`succ`・`next`）・`numFreshNames`（`to_s`・`inspect`）なら
  結果を書き換えできる新しい String にする。`split`・`chars` は要素をそうした配列にする。ほかのクラスのレシーバと開いたクラスのメソッドは対象外
- テストプログラム `tests/programs/fresh_results.rb`（CRuby・Spinel・意味論で一致）

## 信頼する基盤

`harness/fresh_strings.rb`: 書き換えるプログラムで、`split`・`chars` の呼び出しを位置によらず、`upcase`・`downcase`・`reverse`・`succ`・`next`・
`to_s`・`inspect` の呼び出しをしまう位置で `%fresh` に読む（このファイルで同じ名前のメソッドを定義していないとき。`reverse`・`to_s`・`inspect` は
レシーバがリテラル・式展開か `times`・`upto`・`downto` のブロックの引数のときだけ）。メソッドの戻り値の位置も包む。
配列しか代入しない変数への `<<` は、書き換えるプログラムかの判定に数えない。
