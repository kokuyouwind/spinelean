# 任意の引数で起動したプログラムの定理（2026-12-23）

[任意の ARGV を扱う設計](2026-12-23-argv-input-design.md) の手順2。手順1は [差分テストで引数を渡す](2026-12-23-argv-args.md)。

## 決めたこと

- `ARGV` を使うファイルの生成物（`FromRuby/<Module>.lean`）では、プログラム全体が引数の列を受け取る関数 `programWith (args : List String)` に
  なる。`program` は `programWith []`。`ARGV` を使わないファイルの生成物は変わらない。
- 任意の引数の定理は、`bin/spinelean add FILE.rb Module --argv` で登録したファイルだけに書く（`harness/targets.txt` に `argv` が付く）。
  手で書くのは次の4つで、`add` がひな形を作る。

  | 名前 | 内容 |
  | --- | --- |
  | `ArgsOk m args` | 引数の列についての前提。要らなければ `True` |
  | `argsOutput m args` | 引数の列から決まる、プログラム全体の結果（stdout と、止まった理由） |
  | `program_output_args` | 前提を満たすどんな `args` でも、`programWith args` の結果が `argsOutput m args` になる |
  | `args_ok_examples` | 引数なしと、`# argv:` の行に書いた引数が、どちらのモードでも前提を満たす |

- `args_ok_examples` の主張は `# argv:` の行から作り、`bin/spinelean specs` が照合する。満たす引数のない前提で、意味のない定理になるのを
  防ぎ、定理が言う引数の範囲に、差分テストで動かした引数が入っていることも保つ。
- 引数なしの全体の出力の定理（`program_output`）は、これまでどおり `add` が作って自動で証明する。

## 実証

- `tests/programs/argv_total.rb`: 引数を `to_i` で読んで合計する。Spinel モードの前提は、どの引数も読めて、途中までの合計が int64 に収まること。
  CRuby モードでは、どんな引数でも前提を満たす（`argsOk_cruby`）。
- `tests/programs/argv_command.rb`: 引数なしなら使い方、1つ目が `-c` なら残りの引数の数、ほかは引数を1行ずつ出す。`ARGV.shift` で `ARGV` を
  書き換える道も含む。前提はない（どちらのモードでも、すべての引数の列）。

設計のときに試していなかった、引数で処理が分かれるプログラムと、`ARGV` を書き換えるプログラムも、この形で証明できた。

## 残っていること

- 引数の文字列の凍結。`ARGV[0].frozen?` と `ARGV[0] << "z"` は、いまも対象外（手順3。`freeze` の対応のあと）。
- 標準入力と `ENV`。同じ形で足せる見込み（設計の記録の「ほかの外の入力に広げる」）。
