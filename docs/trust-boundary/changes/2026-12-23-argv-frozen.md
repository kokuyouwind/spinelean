# 引数の文字列の凍結（2026-12-23）

決定の記録は [docs/decisions/2026-12-23-argv-frozen.md](../../decisions/2026-12-23-argv-frozen.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ArgvShout.program_output_args`** | `tests/programs/argv_shout.rb` を任意の引数で起動すると、引数ごとに、`!` を足した行と元の引数の行を出す。前提なし |
| `Specs.ArgvShout.shout_frozen_call` | 凍結した String を渡した `shout(s)` は、FrozenError を受け止めて `s + "!"` を返し、状態を変えない |
| `strRef_push_frozen` | 凍結した String への `<<` は FrozenError で、何も変えない（`ArgvLemmas.lean`） |
| `putsO_frozen` | 凍結した String の `puts` は、文字列と同じ1行を出す |
| `denote_argvSetF_seq`・`argvHeapF_const`・`argvHeapF_arr`・`argvHeapF_str` | 凍結した引数の列と `ARGV` を置いたヒープ |
| `inspectChars_isSome` | 文字列の `inspect` は、どんな文字列でも決まる |

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`frozen?` か FrozenError を書いたプログラムで、`ARGV` の要素の `frozen?` と、書き換えたときの FrozenError を拾えるように
なった。`ARGV` の要素の `encoding` も拾える。

## 信頼する基盤

- `SpinelAst.with_argv` と `spinel-sem lean-src` は、AST に `%frozen?` か `FrozenError` があるプログラムで、引数を凍結した String にする
  （同じ判定を2か所に書いている）。
- `harness/string_encoding.rb` は、`ARGV` の要素を UTF-8 と読む（UTF-8 のロケールで起動するという、これまでの前提による）。
- 差分テスト: `tests/programs/argv_frozen.rb` と、`harness/argv_check.rb` の `frozen` のプログラム（ランダムな引数）。
