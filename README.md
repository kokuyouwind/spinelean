# spinel-proof

RubyKaigi 2027 に向けて、Lean 4 で証明したモデルと Ruby / Spinel の実装をつなぐ実験リポジトリ。
人が書くのは **BalasRuby**（CRuby と Spinel の両方で動く Ruby のサブセット）の Ruby のコードで、
その Ruby のコードについての定理を Lean で証明する。ルールと構成は [CLAUDE.md](CLAUDE.md)、
何が証明済み・テスト済み・信頼する基盤かは [docs/trust-boundary.md](docs/trust-boundary.md)。

## BalasRuby のコマンド `bin/balas`

環境変数 `CRUBY`・`SPINEL` を設定し、先に `cd lean && lake build` しておく。

```sh
bin/balas check tests/programs/sieve.rb        # BalasRuby として読めるか（読めないところを行番号つきで）
bin/balas run   tests/programs/sieve.rb        # CRuby・Spinel・意味論（CRuby / Spinel モード）で実行して比べる
bin/balas lean  tests/programs/sieve.rb Sieve  # 意味論の AST と、読める Lean のコード（RubyM）を表示する
bin/balas add   tests/programs/sieve.rb Sieve  # 定理の対象に登録し、ファイル全体の出力の定理を証明する
bin/balas spec  tests/programs/sieve.rb Sieve  # add が書く定理を表示するだけ
```

`add` は次のことをする。

1. `harness/targets.txt` に登録し、`lean/SpinelSem/FromRuby/Sieve.lean`（意味論の AST と、各メソッドの読める Lean のコード
   `Sieve.Code.«m»`、それが評価器と一致する定理 `Sieve.Code.«m_eq»`）を生成する
2. 意味論でファイルを実行し、ファイル全体の出力の定理 `SpinelSem.Specs.Sieve.program_output` を
   `lean/SpinelSem/Specs/Sieve.lean` に書く（CRuby モードと Spinel モードで結果が違えば別々の定理、Spinel モードで対象外なら CRuby モードだけ）
3. `lean/Checks.lean` に `#print axioms` を足し、`lake build` で証明が通ることを確かめる

メソッドの仕様（どんな入力でも成り立つ定理）は `Specs/<Module>.lean` に書き足す。書き方の例は
`lean/SpinelSem/BalasExamples.lean`（fib・gcd）や `lean/SpinelSem/ShowExamples.lean`。

## 検査

`make check` がすべての検査（Lean のビルド、`sorry`・axiom の検査、生成物の鮮度、CRuby・Spinel・意味論の差分テスト、
ランダム差分テストの固定シード、`bin/balas` の確認、TLC）を流す。
