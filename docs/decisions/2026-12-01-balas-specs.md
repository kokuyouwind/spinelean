# 2026-12-01 既存の *Examples.lean を Specs/ にそろえる（BalasRuby 段階25）

## 背景

段階22 で `bin/balas add` が `lean/SpinelSem/Specs/<Module>.lean` に Ruby のファイルごとの定理を作るようにしたが、
段階1〜21 の定理は `BalasExamples.lean`・`StringExamples.lean` などの段階ごとのファイルに残っていた。
Ruby のファイルから定理を探すとき、`Specs/` を見ればよいもの（sieve.rb）と、段階の番号を知らないと見つからないもの（ほかの 32 件）が混ざっていた。
また `bin/balas add` の生成物には「どこから下が手で書く部分か」の印がなく、Ruby のファイルを変えたあとに全体の出力の定理だけを作り直す手段もなかった。

## 決めたこと

- `harness/targets.txt` の全 33 対象に `Specs/<Module>.lean` を置く（名前空間 `SpinelSem.Specs.<Module>`）。
  段階ごとの `*Examples.lean`（22 ファイル）の定理を、どの Ruby のファイルについての定理かで分けて移し、ファイルは消した。
  `RubyExamples.lean`（段階0・凍結）と DSL の例（`Examples.lean`・`GenExamples.lean`）は Ruby のファイルごとの定理ではないので残す。
- 定理の名前は名前空間だけが変わる（例: `SpinelSem.Balas.fib_call` → `SpinelSem.Specs.Fib.fib_call`）。主張と証明は変えていない。
  - 複数の Ruby のファイルで使う定義・補題は補題のファイルに移した: `Sorted`（`HeapLemmas`）、`expectedLines_int`（`SpecSupport`）、
    Ruby のファイルによらない `to_s_to_i_rb`（`StringLemmas`）。
  - do_while.rb の証明は grades.rb の `digitsSpec`・`digits_call` を使うので、`Specs/DoWhile.lean` は `Specs/Grades.lean` を import する。
- 生成物の形: 見出し `/-! ## メソッドの仕様（ここから下は手で書き足す） -/` より上が `bin/balas` の生成部分（全体の出力の定理）、
  下が手で書く仕様。証明に使う補題のファイルの import は、生成された2行の import の下に足してよい。
- `bin/balas specs` を足した。対象ごとに、生成部分が今の Ruby のファイルから作ったものと一致するか、生成された import があるかを確かめる。
  `make check`（`balas-smoke`）で走らせる（これまでの sieve.rb だけの `spec | diff` を置き換えた。33 件で 15 秒ほど）。
  `bin/balas specs --update` は生成部分を作り直し、足した import と見出しの下はそのまま残す。
- 全体の出力の定理の重複: 評価器で計算して `decide +kernel`（か `rfl`）で示していた全体の出力の定理（メソッドの仕様を使わない `*_rb_program` 18 本と
  `do_while_rb_output`）は、生成した `program_output` と同じ主張なので消した。メソッドの仕様から示したもの
  （`fib_rb_program`・`prime_rb_program`・`calendar_rb_output` など）は、仕様と実行結果のつながりを示すので残した。
- `output-by-spec`: fib.rb（`fib(20)`、約 2 万回の呼び出し）は評価器での計算が重く、`decide +kernel` がメモリ不足で落ちる。
  `harness/targets.txt` の3列目に `output-by-spec` と書いた対象は、主張だけを `def ProgramOutput : Prop` として生成し、
  手で書く部分に `theorem program_output : ProgramOutput` を置く（fib.rb は `fib_rb_program` から）。`bin/balas specs` はこの定理があることも確かめる。
  `harness/ruby_to_lean.rb` は3列目を読み飛ばす。

## 変えていないこと

- 凍結した定理（`Correct.lean`、`DenoteCorrect`、段階0 の `RubyExamples.lean`）。fib.rb・gcd.rb の新しい土台からの定理が段階0 と同じ主張であることの
  `example : type_of% ... = type_of% ... := rfl` は `Specs/Fib.lean`・`Specs/Gcd.lean` に残した。
- 信頼する基盤。`bin/balas specs` は証明の外の道具で、定理そのものは Lean が確かめる。

## 今回しないこと

- `p`（決定カードで承認を求めている）
- `bin/balas add` で `output-by-spec` を選ぶこと（今は `decide` が通らなければ add が失敗し、手で3列目を足す）
