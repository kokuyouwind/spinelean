# spinelean

Spinel で書ける Ruby のコードをできるかぎり拾い、そのコードについての証明を Lean 4 で書けるようにするツール。
名前は Spinel と Lean から。[Spinel](https://github.com/matz/spinel) の非公式のツールで、Spinel のプロジェクトとは関係がない。

- 書くのは、CRuby でも Spinel でもそのまま動くふつうの Ruby のコード（Ruby に注釈や新しい構文を足さない）
- `bin/spinelean add` が Ruby のファイルを Lean の意味論の AST と読める Lean のコード（`RubyM`）に写し、ファイル全体の出力の定理を自動で証明する
- メソッドの仕様（どんな入力でも成り立つ性質）は、その読める Lean のコードについて Lean で書き足して証明する
- Lean の意味論が Ruby の挙動を写していることは、CRuby・Spinel・意味論の差分テストで確かめる

```
$ bin/spinelean run tests/programs/fib.rb        # CRuby・Spinel・意味論で動かして比べる
$ bin/spinelean add tests/programs/fib.rb Fib    # 定理の対象にして、全体の出力の定理を証明する
```

```lean
-- lean/SpinelSem/Specs/Fib.lean（手で書き足した仕様）
-- fib.rb の fib は、CRuby モードの意味論で、どんな n でもフィボナッチ数 fibSpec n を出力する
theorem fib_rb_cruby (n : Nat) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel [.defn Fib.fib, .expr (.puts [.call "fib" [.int n]])] =
        DSL.expected (fibSpec n : Int)

-- Spinel モード（Integer は 64 ビット）では、n ≤ 92 なら同じ。93 ≤ n なら RangeError で止まる（fib_rb_spinel_overflow）
theorem fib_rb_spinel (n : Nat) (h : n ≤ 92) : ...
```

扱える Ruby の範囲（spinelean の Ruby）は、Spinel が扱う Ruby の文法要素を網羅するところまで広げていく（計画は [docs/roadmap.md](docs/roadmap.md)）。
メタプログラミング・正規表現・入出力など、Spinel も扱わないものは対象にしない。

## やりたいこと

| やりたいこと | 始める場所 |
| --- | --- |
| Ruby のファイルが spinelean で読めるか、意味論で挙動が定まるかを見る | `bin/spinelean check FILE.rb`（下の「コマンド」） |
| CRuby・Spinel・意味論で動かして比べる | `bin/spinelean run FILE.rb` |
| ふつうの Ruby を spinelean で読める形に書き換える | [docs/spinelean-getting-started.md](docs/spinelean-getting-started.md) |
| Ruby のファイルの出力を定理にする | `bin/spinelean add FILE.rb Module` |
| メソッドの仕様を書いて証明する | [docs/spinelean-spec-guide.md](docs/spinelean-spec-guide.md)、例は `lean/SpinelSem/Specs/Fib.lean`・`Specs/IntGcd.lean` |
| 意味論が Ruby をどう定めているかを読む | `lean/SpinelSem/Eval.lean`、範囲の一覧は [docs/trust-boundary/semantics.md](docs/trust-boundary/semantics.md) |
| 何が証明済みで、何を信じることになるかを見る | [docs/trust-boundary.md](docs/trust-boundary.md)（下の「結果の意味」） |
| よそのテストのプログラムをどれだけ拾えるかを見る | [docs/coverage/](docs/coverage/)（下の「どれだけ拾えるか」） |
| 開発のルールと構成を見る | [CLAUDE.md](CLAUDE.md) |

## 結果の意味

- **証明済み**: 定理は Lean の意味論についてのもの。`lean/SpinelSem/` のすべての定数が `propext`・`Classical.choice`・`Quot.sound` 以外の公理に頼らないことを `make check` が確かめる（`sorry`・`native_decide` も使わない）
- **テスト済み**: 意味論と CRuby・Spinel が同じに動くことは差分テストで確かめている。すべてのプログラムで一致することの証明ではない
- **信じるもの**: Ruby のソースから意味論の AST への変換（Prism と `harness/ast.rb`）、Lean のカーネル。一覧は [docs/trust-boundary.md](docs/trust-boundary.md)
- 意味論が挙動を定めないもの（意味論の対象外）に出会うと、そう知らせて止まる。近い形に読み替えない

## どれだけ拾えるか

`make coverage` が、手で選んでいないプログラムの集まり（Spinel のテストと CRuby の bootstraptest）を spinelean に通し、
読めて意味論の出力が期待どおりの件数と、拾えない理由の多い順を [docs/coverage/](docs/coverage/) に書く。
目的の「できるかぎり拾う」の進み具合はこの数で見る。
2026-12-05 の時点では、Spinel のテスト 8,622 件のうち 564 件、bootstraptest の assert_equal 1,694 件のうち 353 件を拾えている。

## コマンド `bin/spinelean`

はじめて使うときは [docs/spinelean-getting-started.md](docs/spinelean-getting-started.md)（ふつうの Ruby からの書き換え方と、まだ書けないもの）。

環境変数 `CRUBY`・`SPINEL` を設定し、先に `cd lean && lake build` しておく。

```sh
bin/spinelean check tests/programs/sieve.rb        # spinelean で読めるか、意味論で両モードの挙動が定まるか
bin/spinelean run   tests/programs/sieve.rb        # CRuby・Spinel・意味論（CRuby / Spinel モード）で実行して比べる
bin/spinelean lean  tests/programs/sieve.rb Sieve  # 意味論の AST と、読める Lean のコード（RubyM）を表示する
bin/spinelean add   tests/programs/sieve.rb Sieve  # 定理の対象に登録し、ファイル全体の出力の定理を証明する
bin/spinelean add   tests/spinelean_add/heavy_fib.rb HeavyFib --by-spec  # 全体の出力の主張だけを作る（証明は手で書く）
bin/spinelean spec  tests/programs/sieve.rb Sieve  # add が書く定理を表示するだけ（--by-spec も付けられる）
bin/spinelean specs [--update]                     # 全対象の Specs/<Module>.lean の生成部分が Ruby ファイルとそろっているか（--update で作り直す）
```

`add` は次のことをする。

1. `harness/targets.txt` に登録し、`lean/SpinelSem/FromRuby/Sieve.lean`（意味論の AST と、各メソッドの読める Lean のコード
   `Sieve.Code.«m»`、それが評価器と一致する定理 `Sieve.Code.«m_eq»`）を生成する
2. 意味論でファイルを実行し、ファイル全体の出力の定理 `SpinelSem.Specs.Sieve.program_output` を
   `lean/SpinelSem/Specs/Sieve.lean` に書く（CRuby モードと Spinel モードで結果が違えば別々の定理、Spinel モードで対象外なら CRuby モードだけ）
3. Lean で証明が通ることを確かめる。メモリと時間に上限をつけて確かめ
   （`SPINELEAN_LEAN_MEMORY` MB・`SPINELEAN_LEAN_TIMEOUT` 秒、既定は 4096 と 300）、通らなければ 1〜3 の変更を元に戻す

全体の出力の定理は、意味論で計算した出力を Lean のカーネルで `decide +kernel` でもう一度計算して証明するので、
呼び出しやループの回数が多いと重い（fib.rb の `fib(20)` は約 2 万回の呼び出しで、カーネルがメモリ不足で止まる）。
上限で止まったら `add` は変更を元に戻し、`--by-spec` を案内する（段階26）。

```
$ bin/spinelean add tests/spinelean_add/heavy_fib.rb HeavyFib
...
spinelean: 全体の出力の定理を decide +kernel で証明しようとしましたが、重すぎて止まりました: ...: error: (kernel) excessive memory consumption detected
  変更は元に戻しました（作った定理は build/spinelean/HeavyFib.lean に残しています）
  ...
  - 主張だけを作り、証明はメソッドの仕様から手で書く: bin/spinelean add tests/spinelean_add/heavy_fib.rb HeavyFib --by-spec
  - 上限を上げて試す: SPINELEAN_LEAN_MEMORY=<MB> SPINELEAN_LEAN_TIMEOUT=<秒> bin/spinelean add tests/spinelean_add/heavy_fib.rb HeavyFib
```

`--by-spec` は全体の出力の主張（両モードで同じなら `ProgramOutput`、違えば `ProgramOutputCruby`・`ProgramOutputSpinel`）だけを作り、
`harness/targets.txt` の3列目に `output-by-spec` と書く。証明（`theorem program_output : ProgramOutput` など）は見出しの下に手で書き、
書くまで `bin/spinelean specs` と `make check` は通らない。

`check`・`run`・`add` は、意味論が挙動を定めないとき（意味論の対象外・fuel 切れ）に、その理由と止まった場所を出す。
メソッドやブロックの中で止まったら、その行と、そこまでの呼び出しの並びを出す（段階24。`harness/locate.rb`）。
`check` は CRuby モードで挙動が定まらない（`add` で定理を作れない）ときに終了ステータス 1 にする。
`run` は意味論の対象外を不一致とは扱わず、止まるまでの出力が実装の出力と一致するかを知らせる。

```
$ bin/spinelean check tests/spinelean/spinel_out_of_model.rb
spinelean: tests/spinelean/spinel_out_of_model.rb は spinelean で読めます
  メソッド: third(x)
  意味論（CRuby モード）: 定まる（正常に終わる。出力 3 行）
  意味論（Spinel モード）: 意味論の対象外: Float#round with 15 or more digits (...)（8 行目の文を実行している途中）
       8 | puts third(1.0).round(16)
spinelean: bin/spinelean add は CRuby モードの全体の出力の定理だけを作ります

$ bin/spinelean check tests/spinelean/nested_out_of_model.rb
spinelean: tests/spinelean/nested_out_of_model.rb は spinelean で読めます
  メソッド: include_row?(rows, row), check_rows(rows)
  意味論（CRuby モード）: 意味論の対象外: == that calls Comparable#== or compares NaN objects by identity（7 行目を実行している途中。
    呼び出しの並び: include_row? のブロックの 7 行目 ← include_row? の 6 行目 ← check_rows の 14 行目 ← トップレベルの 17 行目）
       7 |     found = true if r == row
  ...
```

メソッドの仕様（どんな入力でも成り立つ定理）は `Specs/<Module>.lean` の「メソッドの仕様（ここから下は手で書き足す）」の
見出しの下に書き足す。`harness/targets.txt` のどの対象にも `Specs/<Module>.lean` があり、書き方の例は
`lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
Ruby のファイルを書き換えて出力が変わったら `bin/spinelean specs --update` で見出しより上（全体の出力の定理）を作り直す
（見出しの下と、足した import は残る）。

## 検査

`make check` がすべての検査（Lean のビルド、`sorry`・axiom の検査、`harness/ast.rb` の表の照合、生成物の鮮度、
CRuby・Spinel・意味論の差分テスト、ランダム差分テストの固定シード、`bin/spinelean` の確認、TLC）を流す。

証明のルール（`sorry`・`axiom`・`native_decide`・`@[implemented_by]` などを使わない。許す公理は `propext`・`Classical.choice`・`Quot.sound` だけ）は、
`scripts/check-proofs.sh` が、ソースの文字の検査と、`lean/SpinelSem/` の全ファイルのすべての定数の検査
（`scripts/AxiomAudit.lean`。凍結した主張のそれぞれに定理があることも見る）の2つで確かめる。
