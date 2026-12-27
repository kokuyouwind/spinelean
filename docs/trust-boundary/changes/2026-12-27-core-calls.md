# 組み込みのクラスの読めないメソッドと、処理系の名前を読む（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-core-calls.md](../../decisions/2026-12-27-core-calls.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`WorkerKind.program_output_input`** | `RUBY_ENGINE` がどんな文字列でも、tests/programs/worker_kind.rb の出力は `jruby` なら `thread`、ほかは `fork` |
| **`WorkerKind.worker_call`** | `worker(engine)` は、どんな文字列でも `kind engine` を返し、状態を変えない |
| `WorkerKind.setEngine_run` | 渡された列の先頭が `RUBY_ENGINE` の値になる |

## 主張の変更

変えていない。`ProgramInput` に、既定値のある欄 `ruby` を足した。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、決定の記録の表の形に広がった。

## 信頼する基盤

- `spinel-sem`（`lean/SpinelRun.lean`）と `harness/ast.rb`・`harness/program_input.rb` が、`ProgramInput.ruby` を定数 `$%ruby` に置く。
  Spinel の値は、固定したコミットのものを `ProgramInput::RUBY` に書き写した。Spinel の固定を変えたら合わせる
- 読む前の書き換えに `ClassNamePass`・`ClassTreePass`・`RubyConstantPass`・`KernelCallPass`・`CoreCallPass` を足し、`ModuleValuePass` の範囲を広げた。信頼するのは次の判定
  - `harness/library_sources/core_calls.rb` の関数が、CRuby 4.0.4 の同じ名前のメソッドと同じ値・例外になること。わからない値では対象外で止まる
  - `ClassTreePass` が読む側の CRuby の上に作る木が、ファイルのものと同じ形になること。木を変えるもので文面に見えないものがないこと
  - モジュールの値にする `M__sr_v` が、クラスの値と違って見えないこと。`x.class`・`superclass`・`new` などでモジュールとクラスの違いが見えうるファイルは読まない
  - 別名を開き直す `class A` が、その行でまだ同じクラスを指していること
- `KeywordBoxPass` は、`M.f(k: 1)` の M がこのファイルのクラスかモジュールなら、M がそれ自身であることを動くときに調べない

確かめているのは `harness/core_call_check.rb`・`harness/module_value_check.rb`・`harness/changed_programs.rb`・`harness/source_rewrite_check.rb`。
