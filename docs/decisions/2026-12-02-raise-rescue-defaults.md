# 段階39: 既定引数・is_a?・raise・rescue・ensure（2026-12-02）

docs/roadmap.md の L1 のうち、Spinel の `builtins/integer.rb` の gcd・lcm を書くのに要る `is_a?`・`raise`・既定引数と、
例外を捕まえる `rescue`・`ensure` を意味論と BalasRuby に足した（L1 の機能追加はユーザーが承認済み）。
`Correct.lean` の主張の文面と凍結した主張（`DenoteCorrect`・`RunDenoteCorrect` など）は変えていない。
`DenoteProof.lean` の帰納法に新しい式の場合と、例外で抜けるときに変数を戻す包み（`excO`）の補題を足して通した。

## 何をしたか

- `Syntax.lean`: `Expr.isA e C`・`Expr.raiseC C e`・`Expr.raiseV e`・`Expr.rescue body arms handlers`・`Expr.ensure body e`、
  rescue の節 `RescueArm`（捕まえるクラスの並びと受ける変数）、`MethodDef.defaults`（後ろの引数の既定値の式）
- `Eval.lean`: 例外のオブジェクトの値 `Value.exc C msg`（`message`・`to_s`・`puts`・`is_a?`）、例外クラスの階層 `excParent`、
  クラスの祖先 `classAncestors`、`raiseCE`・`raiseVE`・`rescueO`・`ensureO`、既定引数の `MethodDef.optOk`・`MethodDef.withDefaults`、
  例外で呼び出しを抜けるときに呼び出した側の変数を戻す `excFix`・`excO`
- `RubyM.lean`: `isAM`・`raiseCM`・`raiseVM`・`rescueM`・`ensureM` と `denote` の場合。`DenoteProof.lean` に `eval_*`・`denote_*`・
  `excO_congr`・`rescueO_congr`・`ensureO_congr` などと帰納法の場合
- `ExcLemmas.lean`: 仕様を証明するための補題（`isAM_run`・`raiseCM_str`・`rescueM_ok`・`rescueM_caught`・`rescueM_caught_var`・
  `ensureM_ok`・`ensureM_exc`・`negM_run` など）
- 目標プログラム `tests/programs/int_gcd.rb`（`Specs/IntGcd.lean`）: Spinel の `builtins/integer.rb`（2026.10.25、2814693f6）の
  `Integer#gcd`・`lcm`・`gcdlcm` を、受け手を第1引数 `x` にしたトップレベルのメソッドに書き写したもの（Spinel 自身がこの形に書き換えて
  コンパイルしている。本体はそのまま）。`int_gcd_call`（整数なら `Int.gcd x y`）・`int_gcd_type_error`（Integer でない引数なら
  TypeError「not an integer」）・`int_lcm_call`（`Int.lcm x y`）を証明した
- `harness/ast.rb`・`SpinelRun.lean`・`Print.lean`: 読み書きと再パースの検査。`Lift.lean` は既定引数のあるメソッドを持ち上げない
- `harness/fuzz_gen.rb`・`harness/fuzz.rb`: `--l1`（と L1 の文を足すプログラム）で、既定引数・引数の数のエラー・`raise`・`rescue`・
  `ensure`・`x rescue y`・`is_a?` を含むプログラムを作る
- テストプログラム: `default_args.rb`・`raise_rescue.rb`・`rescue_control.rb`・`rescue_class.rb`・`is_a.rb`・`raise_uncaught.rb`・
  `rescue_overflow.rb`（lean-out-of-model: spinel）・`spinel_bug_rescue_ivar.rb`（spinel-bug）
- `harness/balas_hints.rb`・`docs/balas-getting-started.md`・`tests/balas/`: 「まだない」の説明を、残った形に入れ替えた

## 決めたこと

### 例外の値と raise

- 例外は `Error.exc C msg`（これまでと同じ）。捕まえたときに変数に入れる値は `Value.exc C msg`。`e.message`・`e.to_s` はメッセージ、
  `puts e` はメッセージを出す。`e.class`・`e.inspect`・`p e`・`e.backtrace` はまだない（意味論の対象外か、`harness/ast.rb` が読まない）
- `raise "m"` は RuntimeError、`raise C` はメッセージがクラス名、`raise C, m`・`raise C.new(m)` はメッセージ m（String でなければ
  意味論の対象外）、`raise e` は受けた例外をそのまま投げ直す。String でも例外でもない値の `raise v` は TypeError
  「exception class/object expected」。C に書けるのは組み込みの例外クラスだけ（`excParent` の 15 個）。自分で定義した例外クラスは
  継承がまだないので入れない。引数なしの `raise`（いま捕まえている例外）は読まない
- 意味論が起こす例外のメッセージ（`divided by 0`・`wrong number of arguments (given 3, expected 1..2)`・`key not found: 3` など）は、
  `rescue => e` と `e.message` で出力に出るようになった。テストプログラムで CRuby・Spinel と一致することを確かめたもの以外は、
  差分テストで食い違いが見つかったら直す

### rescue と ensure

- `begin body rescue C1, C2 => e; h1 rescue => e; h2 ensure e2 end`。節は上から、例外のクラスの祖先に節のクラスが入っている最初の節を選ぶ。
  クラスを書かない節は StandardError。`x rescue y` も StandardError を捕まえる同じ形。メソッドとブロックの本体に書いた rescue・ensure も同じ形
- `ensure` は本体がどう終わっても（例外・`next`・`break`・`return` でも）実行する。fuel 切れと意味論の対象外では実行しない
- 例外で呼び出しを抜けるとき、呼び出した側のローカル変数とフレームに戻す（`invokeO`・`invokeProcArgO`・`invokeProcO`・`blockO`・
  `yieldBlkO`・`callBlockO`）。これまでは例外がプログラムの外まで伝わるだけだったので、抜けたあとの変数は誰も読まなかった。
  `rescue` が入って読めるようになったので、Ruby と同じに戻す。例外を捕まえないプログラムの振る舞いは変わらない
- Spinel モードで、整数のオーバーフローの RangeError（メッセージが `integer overflow` で始まる）を捕まえたときは意味論の対象外。
  Spinel は `while` やブロックの中で増える変数を Bignum に昇格させることがあり、その RangeError が起きるとは限らないため
- proc の `break`・`return`（`brkProc`・`retHome`）が、LocalJumpError を捕まえる節のある rescue を通り抜けようとしたときも意味論の対象外。
  受け止める呼び出しがないときに Ruby ではそこで LocalJumpError になるが、意味論はトップレベルで読み替えている（`topError`）ため
- `else` と `retry` は読まない

### 既定引数

- `def f(a, b = e1, c = e2)`。必須の引数の後ろに並ぶ既定値つきの引数だけ（`def f(a = 1, b)` や `*rest` は読まない）。
  省略した引数には、呼び出したメソッドの中で、左から順に既定値の式を代入してから本体を実行する（前の引数を使える。Ruby と同じ順番）
- 引数の数が合わないと ArgumentError `wrong number of arguments (given n, expected 1..2)`（CRuby・Spinel と一致）
- 既定値の式にはブロック・proc・`yield`・`return`・`next`・`break`・例外・代入などを書かない（`harness/ast.rb` が断る。CRuby との一致を
  確かめていないため）。持ち上げ（`liftMethod`）は既定引数のあるメソッドを持ち上げない（中間表現にない）

### is_a?

- `x.is_a?(C)`・`x.kind_of?(C)`。C は組み込みのクラス・モジュール（Integer・Float・String・Symbol・Array・Hash・Range・Proc・NilClass・
  TrueClass・FalseClass・Numeric・Comparable・Enumerable・Object・Kernel・BasicObject）、組み込みの例外クラスと、ファイルで定義したクラス。
  祖先は CRuby 4.0 の `ancestors` に合わせた（Integer は Integer・Numeric・Comparable・Object・Kernel・BasicObject）

## 入れなかったもの

- 自分で定義した例外クラス（継承の段階で入れる）、引数なしの `raise`、`rescue` の `else` と `retry`、`raise` のキーワード引数
- `e.class`・`e.inspect`・`p e`・`e.backtrace`・`e.full_message`
- `instance_of?`、`Class` や `Module` を値として使う形、`*rest`・キーワード引数・前に置いた既定引数

## 差分テスト

- CRuby 4.0.4・Spinel・意味論（両モード）で、上のテストプログラムと `int_gcd.rb` がすべて一致した
- Spinel のバグを1件見つけた: `rescue => @ivar` で Spinel はインスタンス変数に例外を代入しない（nil のまま）。
  下書きは `reports/2026-12-02-rescue-ivar-reference.md`、回帰は `tests/programs/spinel_bug_rescue_ivar.rb`
- `harness/fuzz.rb --l1` のランダム差分テスト（seed 1 の 40 件・seed 2 の 80 件）と `fuzz-smoke` で、分類できない不一致はなかった
