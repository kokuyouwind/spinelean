# 2026-12-01 bin/balas add --by-spec が呼び出しの仕様と証明のひな形を作る（BalasRuby 段階27）

## 背景

段階26 の `bin/balas add FILE.rb Module --by-spec` は、全体の出力の主張（`ProgramOutput`）だけを作り、証明はすべて手で書く。
fib.rb の `program_output` を見ると、手で書いた部分は 2 つに分かれる。

- メソッドの仕様（`fib_call`: どんな n でも `fibSpec n` を返す）。プログラムごとに考える必要がある
- メソッドの仕様から全体の出力を出す部分（`runDenote_correct` と `callsProgramE_correct` をつなぎ、出力の文字列を合わせる）。
  プログラムの形が決まれば機械的に書ける

後者を毎回手で書くのは無駄で、書き方も見つけにくい。また、手で書く部分の書き始め（`table_call_pure` と `Code.<メソッド>_eq` で本体を
読める Lean のコードにするところ）も毎回同じ。

## 決めたこと

- `spinel-sem lean-calls <mode> <fuel>` を足した。`def` の列の後に `puts f(リテラル, ...)` の列が続くプログラム（`callsProgramE` の形）で、
  トップレベルの呼び出しをそれぞれ評価器（`table`）で実行し、引数と返した値を Lean の項で出す。
  引数はリテラル（整数・文字列・true/false/nil）に限り、呼び出しが状態を変える（出力する・オブジェクトを作る）か、返す値がオブジェクトか Float なら作らない。
- `bin/balas spec/add --by-spec` は、この形のプログラムなら生成部分に次を足す。
  - `methods`: トップレベルの呼び出しの時点のメソッド表
  - `CallSpecs`（両モードで同じなら `CallSpecs (m : IntMode)`、違えば `CallSpecsCruby`・`CallSpecsSpinel`）:
    呼び出しがそれぞれ、状態を変えずに計算した値を返すこと（`∃ N, ∀ k, N ≤ k → ∀ st, table methods k f args {mode, fuel := k} st = (.ok v, st)`）
  - `program_output_of_calls : (∀ m, CallSpecs m) → ProgramOutput`（モード別なら `program_output_cruby_of_calls` など）。
    `callsProgramE_correct` に当てはめ、引数の評価は `rfl`（モードで場合分け）で、自動で証明する
- `add --by-spec` は、手で書く部分にひな形を書く: メソッドごとの `<メソッド名>_call`（`table_call_pure` と `Code.«f_eq»` まで書き、
  返す値と残りの証明が `sorry`）、`call_specs`（`sorry`）、`theorem program_output : ProgramOutput := program_output_of_calls call_specs`。
  引数の型は、トップレベルの呼び出しの引数から決める（整数は Int、文字列は String、真偽値は Bool、呼ばれないメソッドは Value）。
  `sorry` を含むが Lean は通るので、`add` の Lean での確かめ（段階26）もそのまま使う。
- `bin/balas specs` は、手で書く部分に `sorry` が残っていたら知らせる（`scripts/check-proofs.sh` も止める）。
- 生成部分の頭の説明に、仕様の書き方の手引き `docs/balas-spec-guide.md` を足した（全 33 対象の生成部分がこの 1 行だけ変わる）。
- fib.rb（`output-by-spec`）の生成部分にも `CallSpecs`・`program_output_of_calls` ができたので、`program_output` を
  `program_output_of_calls call_specs` で書き直した（`call_specs` は `fib_call` から）。前の `fib_rb_program` は残した。
- `harness/balas_add_check.rb` に、`tests/balas_add/calls.rb` を `--by-spec` で add してひな形ができ、`specs` が `sorry` を知らせ、
  ひな形を埋めた例（`tests/balas_add/BalasCalls.hand.lean`）に置き換えると Lean と `specs` が通ることを足した。

対象 33 件のうち、この形のものは 10 件（fib・gcd・prime・collatz・even_odd・palindrome・calendar・grades・early_return・do_while）。
10 件すべてで、生成部分とひな形（`sorry` つき）が Lean を通ることを確かめた。

## 変えていないこと

- 意味論・凍結した定理・既存の定理の主張。足した Lean の定理は生成物の `program_output_of_calls` と fib.rb の `call_specs` だけ。
- 信頼する基盤。`spinel-sem lean-calls` は値を決めるだけで、値が違えば `program_output_of_calls` か `call_specs` の証明が通らない。

## 今回しないこと

- トップレベルに代入やループがあるプログラムのひな形（トップレベルの文ごとの仕様が要る）。
- 呼び出しの引数がリテラルでないもの（Float のリテラル、式）・オブジェクトを返すメソッド。
- メソッドの仕様（返す値の式）そのものの推測。
