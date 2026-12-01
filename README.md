# spinel-proof

RubyKaigi 2027 に向けて、Lean 4 で証明したモデルと Ruby / Spinel の実装をつなぐ実験リポジトリ。
人が書くのは **BalasRuby**（CRuby と Spinel の両方で動く Ruby のサブセット）の Ruby のコードで、
その Ruby のコードについての定理を Lean で証明する。ルールと構成は [CLAUDE.md](CLAUDE.md)、
何が証明済み・テスト済み・信頼する基盤かは [docs/trust-boundary.md](docs/trust-boundary.md)。

## BalasRuby のコマンド `bin/balas`

環境変数 `CRUBY`・`SPINEL` を設定し、先に `cd lean && lake build` しておく。

```sh
bin/balas check tests/programs/sieve.rb        # BalasRuby として読めるか、意味論で両モードの挙動が定まるか
bin/balas run   tests/programs/sieve.rb        # CRuby・Spinel・意味論（CRuby / Spinel モード）で実行して比べる
bin/balas lean  tests/programs/sieve.rb Sieve  # 意味論の AST と、読める Lean のコード（RubyM）を表示する
bin/balas add   tests/programs/sieve.rb Sieve  # 定理の対象に登録し、ファイル全体の出力の定理を証明する
bin/balas spec  tests/programs/sieve.rb Sieve  # add が書く定理を表示するだけ
bin/balas specs [--update]                     # 全対象の Specs/<Module>.lean の生成部分が Ruby ファイルとそろっているか（--update で作り直す）
```

`add` は次のことをする。

1. `harness/targets.txt` に登録し、`lean/SpinelSem/FromRuby/Sieve.lean`（意味論の AST と、各メソッドの読める Lean のコード
   `Sieve.Code.«m»`、それが評価器と一致する定理 `Sieve.Code.«m_eq»`）を生成する
2. 意味論でファイルを実行し、ファイル全体の出力の定理 `SpinelSem.Specs.Sieve.program_output` を
   `lean/SpinelSem/Specs/Sieve.lean` に書く（CRuby モードと Spinel モードで結果が違えば別々の定理、Spinel モードで対象外なら CRuby モードだけ）
3. `lean/Checks.lean` に `#print axioms` を足し、`lake build` で証明が通ることを確かめる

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
  意味論（CRuby モード）: 意味論の対象外: == between different arrays compares elements, ...（7 行目を実行している途中。
    呼び出しの並び: include_row? のブロックの 7 行目 ← include_row? の 6 行目 ← check_rows の 14 行目 ← トップレベルの 17 行目）
       7 |     found = true if r == row
  ...
```

メソッドの仕様（どんな入力でも成り立つ定理）は `Specs/<Module>.lean` の「メソッドの仕様（ここから下は手で書き足す）」の
見出しの下に書き足す。`harness/targets.txt` の全 33 対象に `Specs/<Module>.lean` があり、書き方の例は
`lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
Ruby のファイルを書き換えて出力が変わったら `bin/balas specs --update` で見出しより上（全体の出力の定理）を作り直す
（見出しの下と、足した import は残る）。全体の出力を評価器で計算すると重いもの（fib.rb の `fib(20)`）は、
`harness/targets.txt` の3列目に `output-by-spec` と書くと主張（`ProgramOutput`）だけが生成され、証明はメソッドの仕様から手で書く。

## 検査

`make check` がすべての検査（Lean のビルド、`sorry`・axiom の検査、生成物の鮮度、CRuby・Spinel・意味論の差分テスト、
ランダム差分テストの固定シード、`bin/balas` の確認、TLC）を流す。
