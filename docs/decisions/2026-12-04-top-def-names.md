# トップレベルの def の名前の検査を意味論に入れる（2026-12-04）

段階79 のあとの検証（`docs/decisions/2026-12-04-receiverless-calls.md`）で、トップレベルの `def` に使えない名前
（Object・Kernel・main がすでに持つ名前と、Ruby が値に暗黙に問い合わせる名前）の検査を `harness/ast.rb`（`top_def_name`）に入れた。
検査が読み手（信頼する基盤）にしかないので、定理の対象の AST を手で書いたり、読み手が検査を落としたりすると、
意味論は CRuby と食い違う形（`def puts(x)`、`def to_ary` など）を、ただの関数の定義として実行してしまう。

**ユーザーの承認（2026-12-04）**: 「トップレベルの def の名前の検査はおそらく意味論に入れるほうが適切。例外的に凍結した仕様を拡張する形で入れてよい」。

## 決めたこと

- `Eval.lean` に `topReservedNames`（トップレベルに定義させない名前 181 個）、`topNameOk`・`topDefOk`、`topDefError` を足し、
  `runTop` は名前が `topDefOk` でない `def` を意味論の対象外（`outOfModel`）にする。翻訳の側の `denoteTop`（`RubyM.lean`）も同じにする
- `topReservedNames` は `harness/ast.rb` の `TOP_RESERVED` と `CoreMethods::OBJECT`（固定した CRuby 4.0.4 で調べた Object・Kernel・main の
  メソッド）を合わせたものと同じ並び。`make check` の `tables-check` が `spinel-sem tables` の出力と照合する
  （CRuby の版を上げて `core_methods.rb` を作り直したら、`topReservedNames` も合わせて直す）
- `harness/ast.rb` の `top_def_name` はそのまま残す（読むときに場所つきで知らせるため）。これで、読み手が検査を落としても、
  意味論で実行した結果（と定理）は「意味論の対象外」になり、CRuby と食い違う値にはならない
- 整形式 `GenFn.WF`・`RecFn.WF` に「関数の名前が `topNameOk`」を足す（下の「定理の主張の変更」）

## 定理の主張の変更

凍結した主張（`Correct.lean`）の文面は変えていない。変えたのは、主張が使う定義 `runProgram`（`runTop`）・`runDenote`（`denoteTop`）と、
整形式 `GenFn.WF`・`RecFn.WF` の中身。

| 主張 | 変更前 | 変更後 | 方向 |
| --- | --- | --- | --- |
| `CodegenCorrectCRuby`・`CodegenCorrectSpinel`・`CodegenCorrect`・`CodegenExact`（`RecFn`） | `f.WF` は名前が `validIdent` | `f.WF` は名前が `validIdent` かつ `topNameOk` | 弱める（対象の関数が減る。ユーザー承認済み） |
| `GenCodegenCorrectCRuby`・`GenCodegenCorrectSpinel`・`GenCodegenRangeErrorSpinel`・`GenCodegenCorrect`・`GenCodegenExact`（`GenFn`） | 同上 | 同上 | 弱める（同上） |
| `LiftMethodCorrect`・`LiftProgramCorrect` | `liftMethod` は `GenFn.WF` を確かめる | 同じ（`WF` が名前の検査を含むので、名前が `topNameOk` でないメソッドは持ち上がらない） | 弱める（同上） |
| `DenoteCorrect`・`RunDenoteCorrect` | `runTop` と `denoteTop` の一致 | 両方に同じ検査を足したので、文面も成り立つ範囲も同じ | 変わらない |

`topNameOk` でない名前の関数から生成したプログラムは、意味論では `def` のところで意味論の対象外になるので、前提を足さないと主張が偽になる。
`validIdent` は以前から `puts` を除いていたが、`p`・`print`・`format`・`loop`・`to_s` などは除いていなかった。
既存の例（`fact`・`fib`・`ack`・`gcd` など）と、`tests/programs/` の定理の対象はどれも新しい条件を満たす（`decide +kernel` でそのまま通る）。

凍結していない補題の変更:

- `denoteTop_defn` に前提 `topDefOk m = true` を足した
- `denoteTop_defs` に前提 `ds.all topDefOk = true` を足した
- `callsProgram_correct`・`callProgram_correct`・`callsProgramE_correct`（と `Specs/DateJd.lean` の同じ形の補題）に、
  既定の証明 `by decide +kernel` つきの前提 `ds.all topDefOk = true` を足した（呼び出し側は変えていない）

## あわせて直したこと

- `Eval.lean` の `invokeO` の「メソッド表で見つけたとき」の枝は `invokeDefO` と同じ中身だったので、`invokeDefO` を呼ぶようにした
  （意味は変わらない）。`DenoteProof.lean` の `invokeO_congr`・`invokeO_eventually` はその枝で `invokeDefO_congr`・`invokeDefO_eventually` を使う。
  `invokeO` を開いて計算する証明は、`simp` に `invokeDefO` も渡す
- Ruby が値に暗黙に問い合わせる名前の一覧を、CRuby 4.0.4 のソースからも確かめた（`harness/implicit_calls_source.rb`）。
  ソースの `rb_funcall`・`rb_check_funcall`・`rb_respond_to`・`rb_check_convert_type` などに渡しているメソッドの名前 107 個のうち、
  46 個はトップレベルに定義できない名前に入っていて、残りの 61 個は「呼ぶ相手がその名前を必ず持つ」（例外の `message`、Module の `included`、
  $stdout の `write` など）か「意味論にない操作・クラスの内部」（Complex・Rational・Time・Set・Fiber のスケジューラなど）だった。
  実測（`implicit_calls_probe.rb`）で見つけた 18 個はどれもソースでも見つかった。新しく足す名前はなかった。
  CRuby のソースは環境にないので `make check` には入れず、CRuby の版を上げたときに手で流す
