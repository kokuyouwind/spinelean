# spinelean

Spinel で書ける Ruby コードをできるかぎり拾い、そのコードに関する証明を Lean 4 で書けるようにするツール。
名前は Spinel と Lean に由来する。読み方は「スピネリーン」（英語では /spɪnəˈliːn/、spi-ne-LEAN のように、最後を伸ばして Lean と同じ音で終える）。[Spinel](https://github.com/matz/spinel) 向けの非公式ツールであり、Spinel プロジェクトとは関係がない。

- 書くのは、CRuby でも Spinel でもそのまま動く通常の Ruby コード（Ruby に注釈や新しい構文を足さない）
- `bin/spinelean add` が Ruby ファイルを Lean 意味論の AST と読める形の Lean コード（`RubyM`）に写し、ファイル全体の出力に関する定理を自動で証明する
- メソッドの仕様（どんな入力でも成り立つ性質）は、その読める形の Lean コードに対して Lean で書き足して証明する
- Lean の意味論が Ruby の挙動を再現していることは、CRuby・Spinel・意味論の差分テストで確かめる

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

扱える Ruby の範囲（spinelean の Ruby）は、Spinel が対応する Ruby の文法要素を網羅するところまで広げていく（計画は [docs/roadmap.md](docs/roadmap.md)）。
メタプログラミング・正規表現・入出力など、Spinel も扱わない機能は対象にしない。

## やりたいこと

| やりたいこと | 始める場所 |
| --- | --- |
| Ruby ファイルが spinelean で読めるか、意味論で挙動が定まるか確認する | `bin/spinelean check FILE.rb`（下の「コマンド」） |
| CRuby・Spinel・意味論で実行して結果を比べる | `bin/spinelean run FILE.rb` |
| 通常の Ruby を spinelean で読める書き方に直す | [docs/spinelean-getting-started.md](docs/spinelean-getting-started.md) |
| Ruby ファイルの出力を定理にする | `bin/spinelean add FILE.rb Module` |
| メソッドの仕様を書いて証明する | [docs/spinelean-spec-guide.md](docs/spinelean-spec-guide.md)、例は `lean/SpinelSem/Specs/Fib.lean`・`Specs/IntGcd.lean` |
| 意味論が Ruby をどう定義しているか読む | `lean/SpinelSem/Eval.lean`、範囲の一覧は [docs/trust-boundary/semantics.md](docs/trust-boundary/semantics.md) |
| 何が証明済みで、何を信頼の前提とするか確認する | [docs/trust-boundary.md](docs/trust-boundary.md)（下の「結果の意味」） |
| 外部テストのプログラムをどれだけ拾えるか確認する | [docs/coverage/](docs/coverage/)（下の「どれだけ拾えるか」） |
| 開発ルールと構成を確認する | [CLAUDE.md](CLAUDE.md) |

## 結果の意味

- 証明済み: 定理は Lean の意味論について成り立つ。`lean/SpinelSem/` 内のすべての定数が `propext`・`Classical.choice`・`Quot.sound` 以外の公理に依存しないことを `make check` で確かめる（`sorry`・`native_decide` も使わない）
- テスト済み: 意味論と CRuby・Spinel が同じように動くことは差分テストで確かめている。すべてのプログラムで一致すると証明したわけではない
- 信頼する前提: Ruby ソースから意味論の AST への変換（Prism と `harness/ast.rb`）と Lean カーネル。一覧は [docs/trust-boundary.md](docs/trust-boundary.md)
- 意味論で挙動を定めていないもの（意味論の対象外）に出会うと、その旨を知らせて停止する。近い処理に読み替えたりはしない

## どれだけ拾えるか

`make coverage` は、人手で選別していないプログラム群（Spinel のテストと CRuby の bootstraptest）を spinelean に通し、
読み込めて意味論の出力が期待どおりだった件数と、拾えない理由を件数の多い順に [docs/coverage/](docs/coverage/) へ記録する。
「できるかぎり拾う」という目的の進み具合は、この件数で測る。
2026-12-05 時点では、Spinel のテスト 8,622 件のうち 564 件、bootstraptest の assert_equal 1,694 件のうち 353 件を拾えている。

## コマンド `bin/spinelean`

はじめて使うときは [docs/spinelean-getting-started.md](docs/spinelean-getting-started.md) を参照する（通常の Ruby からの書き換え方と、まだ書けない構文をまとめている）。

環境変数 `CRUBY`・`SPINEL` を設定し、あらかじめ `cd lean && lake build` を実行しておく。

```sh
bin/spinelean check tests/programs/sieve.rb        # spinelean で読めるか、意味論で両モードの挙動が定まるか
bin/spinelean run   tests/programs/sieve.rb        # CRuby・Spinel・意味論（CRuby / Spinel モード）で実行して比べる
bin/spinelean lean  tests/programs/sieve.rb Sieve  # 意味論の AST と、読める Lean のコード（RubyM）を表示する
bin/spinelean add   tests/programs/sieve.rb Sieve  # 定理の対象に登録し、ファイル全体の出力の定理を証明する
bin/spinelean add   tests/spinelean_add/heavy_fib.rb HeavyFib --by-spec  # 全体の出力の主張だけを作る（証明は手で書く）
bin/spinelean spec  tests/programs/sieve.rb Sieve  # add が書く定理を表示するだけ（--by-spec も付けられる）
bin/spinelean specs [--update]                     # 全対象の Specs/<Module>.lean の生成部分が Ruby ファイルとそろっているか（--update で作り直す）
```

`add` は次の手順を実行する。

1. `harness/targets.txt` に対象を登録し、`lean/SpinelSem/FromRuby/Sieve.lean` を生成する。このファイルには意味論の AST、各メソッドの読める形の Lean コード `Sieve.Code.«m»`、およびそれが評価器と一致する定理 `Sieve.Code.«m_eq»` が含まれる
2. 意味論でファイルを実行し、ファイル全体の出力を示す定理 `SpinelSem.Specs.Sieve.program_output` を `lean/SpinelSem/Specs/Sieve.lean` に書き出す（CRuby モードと Spinel モードで結果が異なれば別々の定理になり、Spinel モードで対象外なら CRuby モードだけを書く）
3. メモリと時間に上限（`SPINELEAN_LEAN_MEMORY` MB・`SPINELEAN_LEAN_TIMEOUT` 秒、デフォルトは 4096 と 300）を設けて Lean で証明が通るか確認し、通らなければ 1〜3 の変更を元に戻す

ファイル全体の出力に関する定理は、意味論で計算した出力を Lean カーネルの `decide +kernel` で再計算して証明するため、呼び出しやループの回数が多いと重くなる（fib.rb の `fib(20)` は約 2 万回の呼び出しになり、カーネルがメモリ不足で停止する）。
上限に達して停止した場合、`add` は変更を元に戻し、`--by-spec` の利用を案内する（段階26）。

```
$ bin/spinelean add tests/spinelean_add/heavy_fib.rb HeavyFib
...
spinelean: 全体の出力の定理を decide +kernel で証明しようとしましたが、重すぎて止まりました: ...: error: (kernel) excessive memory consumption detected
  変更は元に戻しました（作った定理は build/spinelean/HeavyFib.lean に残しています）
  ...
  - 主張だけを作り、証明はメソッドの仕様から手で書く: bin/spinelean add tests/spinelean_add/heavy_fib.rb HeavyFib --by-spec
  - 上限を上げて試す: SPINELEAN_LEAN_MEMORY=<MB> SPINELEAN_LEAN_TIMEOUT=<秒> bin/spinelean add tests/spinelean_add/heavy_fib.rb HeavyFib
```

`--by-spec` はファイル全体の出力に関する主張（両モードで同じなら `ProgramOutput`、異なれば `ProgramOutputCruby`・`ProgramOutputSpinel`）だけを生成し、`harness/targets.txt` の3列目に `output-by-spec` と記録する。証明（`theorem program_output : ProgramOutput` など）は見出しの下へ手動で書き足し、書き終えるまで `bin/spinelean specs` と `make check` は通らない。

`check`・`run`・`add` は、意味論で挙動が定まらないとき（意味論の対象外や fuel 切れ）に、その理由と停止位置を表示する。
メソッドやブロックの途中で止まった場合は、その行とそこまでの呼び出し経路を表示する（段階24、`harness/locate.rb`）。
`check` は CRuby モードで挙動が定まらない（`add` で定理を作れない）場合に終了ステータス 1 を返す。
`run` は意味論の対象外を不一致とはみなさず、停止前までの出力が実装の出力と一致するかを報告する。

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

メソッドの仕様（どんな入力でも成り立つ定理）は、`Specs/<Module>.lean` の見出し「メソッドの仕様（ここから下は手で書き足す）」より下に書き足す。`harness/targets.txt` に登録されたすべての対象に `Specs/<Module>.lean` があり、`lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean` が書き方の例になる。
Ruby ファイルを書き換えて出力が変わったら、`bin/spinelean specs --update` で見出しより上にある全体の出力定理を作り直す（見出しより下と追加した import はそのまま残る）。

## 検査

`make check` はすべての検査を一括で実行する。対象は Lean のビルド、`sorry`・axiom の検査、`harness/ast.rb` の表の照合、生成物の鮮度、CRuby・Spinel・意味論の差分テスト、固定シードのランダム差分テスト、`bin/spinelean` の動作確認、TLC である。

証明ルール（`sorry`・`axiom`・`native_decide`・`@[implemented_by]` などを使わず、許可する公理は `propext`・`Classical.choice`・`Quot.sound` のみ）は `scripts/check-proofs.sh` が次の2段階で確かめる。1つはソース上の文字列検査、もう1つは `scripts/AxiomAudit.lean` による `lean/SpinelSem/` 全ファイルの全定数の検査（凍結した各主張に対応する定理が存在するかの確認も含む）である。
