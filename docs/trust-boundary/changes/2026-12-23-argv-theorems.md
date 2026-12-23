# 任意の引数で起動したプログラムの定理（2026-12-23）

決定の記録は [docs/decisions/2026-12-23-argv-theorems.md](../../decisions/2026-12-23-argv-theorems.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArgvTotal.program_output_args`** | `tests/programs/argv_total.rb` を任意の引数で起動すると、`to_i` で読んだ値の合計と引数の数を出す（前提 `ArgsOk`: Spinel モードで int64 に収まるなど。CRuby モードではいつも成り立つ: `argsOk_cruby`） |
| **`Specs.ArgvCommand.program_output_args`** | `tests/programs/argv_command.rb` を任意の引数で起動したときの出力。引数なし・`-c`・ほかで分かれる。前提なし |
| `Specs.ArgvTotal.total_call` | `total(xs)` は、文字列の配列なら `ARGV` でなくても、読んだ整数の合計を返す |
| `denote_argvSet`・`denote_argvSet_seq`・`denote_argv`・`denote_argv_send` | `ARGV` に引数の列を置く式と、`ARGV` の参照・引数のないメソッドの呼び出し（`ArgvLemmas.lean`） |

## 主張の変更

なし。`ProgramOutputArgs`（主張の形）を新しく定義した。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

- `spinel-sem lean-src` は、`ARGV` を使うプログラムで、定数 `ARGV` の最初の値（空の配列）を `args.map .str` に替えた `programWith` を出す。
  差分テストで使う `SpinelAst.with_argv` と同じ差し替え。
- 任意の引数の定理は、次の2つを前提にする。OS から渡った引数の列が、CRuby と Spinel の `ARGV` に順番どおり入ること（`argv-check` で
  確かめる）。UTF-8 のロケールで起動し、引数がどれも正しい UTF-8 であること。
- `program`（引数なし）についての定理が、引数なしで起動したときの動きだけを言うことは変わらない。
