# 単項の + と ~

docs/decisions/2026-12-07-unary-plus.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.UnaryPlus.flip_call`** | `flip(n)`（`~n`）は `-n - 1` を返し、状態を変えない（どちらのモードでも。`tests/programs/unary_plus.rb`） |
| `Specs.UnaryPlus.flip_flip` | `flip` を2回呼ぶと元の n に戻る |
| **`Specs.UnaryPlus.mag_call`** | `mag(x)`（`x < 0 ? -x : +x`）は x の絶対値を返し、状態を変えない（Spinel モードでは `-x` が int64 に収まる前提） |
| **`Specs.UnaryPlus.tag_call`** | `tag(s)`（`+"<" + s + ">"`）は `"<" ++ s ++ ">"` を返し、状態を変えない |
| `Specs.UnaryPlus.evalSend_int_tilde`・`evalSend_int_pos`・`evalSend_str_pos` | 単項の組み込みのメソッドの値（`rfl`） |

## 主張の変更

変えていない（凍結した主張も、既存の補題も）。

## 意味論の範囲

`Eval.lean` に `evalUnary` を足した。`evalSendMore` の最後の場合（意味論の対象外）の前に呼ぶ。

- `+x`（`+@`）: Integer・Float・String はその値を返す。String#+@ の「凍結していれば複製」は、意味論の文字列に書き換えも同一性もないので見えない
- `~n`（Integer#~）: `-n - 1`
- `builtinMethodNames` に Integer の `+@`・`~`、Float の `+@`、String の `+@` を足した

`evalSend` の場合の並びに足すと、文字列リテラルの場合分けが長くなり、`simp [evalSend, evalSendMore]` で展開する既存の証明
（`EnumNextLemmas`・`Specs/EnumStats` など4つ）が heartbeats の上限を超えたので、別の関数にした。
テストプログラム `unary_plus.rb` は CRuby・Spinel・意味論で一致する。

## 信頼する基盤

`harness/ast.rb` の `SENDS` に `+@`・`~` を足した（`+x`・`~x` をレシーバつきの呼び出し `x.+@`・`x.~` として読む。読み替えはしていない）。
