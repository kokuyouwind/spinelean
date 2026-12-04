# spinel-proof

RubyKaigi 2027 に向けて、Lean 4 で証明したモデルと Ruby / Spinel の実装をつなぐ実験リポジトリ。
人が書くのは **BalasRuby**（CRuby と Spinel の両方で動く Ruby のサブセット）の Ruby のコードで、
その Ruby のコードについての定理を Lean で証明する。ルールと構成は [CLAUDE.md](CLAUDE.md)、
何が証明済み・テスト済み・信頼する基盤かは [docs/trust-boundary.md](docs/trust-boundary.md)。

## BalasRuby のコマンド `bin/balas`

はじめて使うときは [docs/balas-getting-started.md](docs/balas-getting-started.md)（ふつうの Ruby からの書き換え方と、まだ書けないもの）。

環境変数 `CRUBY`・`SPINEL` を設定し、先に `cd lean && lake build` しておく。

```sh
bin/balas check tests/programs/sieve.rb        # BalasRuby として読めるか、意味論で両モードの挙動が定まるか
bin/balas run   tests/programs/sieve.rb        # CRuby・Spinel・意味論（CRuby / Spinel モード）で実行して比べる
bin/balas lean  tests/programs/sieve.rb Sieve  # 意味論の AST と、読める Lean のコード（RubyM）を表示する
bin/balas add   tests/programs/sieve.rb Sieve  # 定理の対象に登録し、ファイル全体の出力の定理を証明する
bin/balas add   tests/balas_add/heavy_fib.rb HeavyFib --by-spec  # 全体の出力の主張だけを作る（証明は手で書く）
bin/balas spec  tests/programs/sieve.rb Sieve  # add が書く定理を表示するだけ（--by-spec も付けられる）
bin/balas specs [--update]                     # 全対象の Specs/<Module>.lean の生成部分が Ruby ファイルとそろっているか（--update で作り直す）
```

`add` は次のことをする。

1. `harness/targets.txt` に登録し、`lean/SpinelSem/FromRuby/Sieve.lean`（意味論の AST と、各メソッドの読める Lean のコード
   `Sieve.Code.«m»`、それが評価器と一致する定理 `Sieve.Code.«m_eq»`）を生成する
2. 意味論でファイルを実行し、ファイル全体の出力の定理 `SpinelSem.Specs.Sieve.program_output` を
   `lean/SpinelSem/Specs/Sieve.lean` に書く（CRuby モードと Spinel モードで結果が違えば別々の定理、Spinel モードで対象外なら CRuby モードだけ）
3. `lean/Checks.lean` に `#print axioms` を足し、Lean で証明が通ることを確かめる。メモリと時間に上限をつけて確かめ
   （`BALAS_LEAN_MEMORY` MB・`BALAS_LEAN_TIMEOUT` 秒、既定は 4096 と 300）、通らなければ 1〜3 の変更を元に戻す

全体の出力の定理は、意味論で計算した出力を Lean のカーネルで `decide +kernel` でもう一度計算して証明するので、
呼び出しやループの回数が多いと重い（fib.rb の `fib(20)` は約 2 万回の呼び出しで、カーネルがメモリ不足で止まる）。
上限で止まったら `add` は変更を元に戻し、`--by-spec` を案内する（段階26）。

```
$ bin/balas add tests/balas_add/heavy_fib.rb HeavyFib
...
balas: 全体の出力の定理を decide +kernel で証明しようとしましたが、重すぎて止まりました: ...: error: (kernel) excessive memory consumption detected
  変更は元に戻しました（作った定理は build/balas/HeavyFib.lean に残しています）
  ...
  - 主張だけを作り、証明はメソッドの仕様から手で書く: bin/balas add tests/balas_add/heavy_fib.rb HeavyFib --by-spec
  - 上限を上げて試す: BALAS_LEAN_MEMORY=<MB> BALAS_LEAN_TIMEOUT=<秒> bin/balas add tests/balas_add/heavy_fib.rb HeavyFib
```

`--by-spec` は全体の出力の主張（両モードで同じなら `ProgramOutput`、違えば `ProgramOutputCruby`・`ProgramOutputSpinel`）だけを作り、
`harness/targets.txt` の3列目に `output-by-spec` と書く。証明（`theorem program_output : ProgramOutput` など）は見出しの下に手で書き、
書いたら `bin/balas specs --update` で `lean/Checks.lean` に `#print axioms` を足す（書くまで `bin/balas specs` と `make check` は通らない）。

`check`・`run`・`add` は、意味論が挙動を定めないとき（意味論の対象外・fuel 切れ）に、その理由と止まった場所を出す。
メソッドやブロックの中で止まったら、その行と、そこまでの呼び出しの並びを出す（段階24。`harness/locate.rb`）。
`check` は CRuby モードで挙動が定まらない（`add` で定理を作れない）ときに終了ステータス 1 にする。
`run` は意味論の対象外を不一致とは扱わず、止まるまでの出力が実装の出力と一致するかを知らせる。

```
$ bin/balas check tests/balas/spinel_out_of_model.rb
balas: tests/balas/spinel_out_of_model.rb は BalasRuby として読めます
  メソッド: third(x)
  意味論（CRuby モード）: 定まる（正常に終わる。出力 3 行）
  意味論（Spinel モード）: 意味論の対象外: Float#round with 15 or more digits (...)（8 行目の文を実行している途中）
       8 | puts third(1.0).round(16)
balas: bin/balas add は CRuby モードの全体の出力の定理だけを作ります

$ bin/balas check tests/balas/nested_out_of_model.rb
balas: tests/balas/nested_out_of_model.rb は BalasRuby として読めます
  メソッド: include_row?(rows, row), check_rows(rows)
  意味論（CRuby モード）: 意味論の対象外: == that calls Comparable#== or compares NaN objects by identity（7 行目を実行している途中。
    呼び出しの並び: include_row? のブロックの 7 行目 ← include_row? の 6 行目 ← check_rows の 14 行目 ← トップレベルの 17 行目）
       7 |     found = true if r == row
  ...
```

メソッドの仕様（どんな入力でも成り立つ定理）は `Specs/<Module>.lean` の「メソッドの仕様（ここから下は手で書き足す）」の
見出しの下に書き足す。`harness/targets.txt` のどの対象にも `Specs/<Module>.lean` があり、書き方の例は
`lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
Ruby のファイルを書き換えて出力が変わったら `bin/balas specs --update` で見出しより上（全体の出力の定理）を作り直す
（見出しの下と、足した import は残る）。`bin/balas specs` は `lean/Checks.lean` に各対象の import と `#print axioms` があることも確かめる。

## 検査

`make check` がすべての検査（Lean のビルド、`sorry`・axiom の検査、`harness/ast.rb` の表の照合、生成物の鮮度、
CRuby・Spinel・意味論の差分テスト、ランダム差分テストの固定シード、`bin/balas` の確認、TLC）を流す。

証明のルール（`sorry`・`axiom`・`native_decide`・`@[implemented_by]` などを使わない。許す公理は `propext`・`Classical.choice`・`Quot.sound` だけ）は、
`scripts/check-proofs.sh` が、ソースの文字の検査、`lean/Checks.lean` の `#print axioms`、`lean/SpinelSem/` の全ファイルのすべての定数の検査
（`scripts/AxiomAudit.lean`）の3つで確かめる。
