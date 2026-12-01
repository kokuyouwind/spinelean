# 2026-12-01 --by-spec の文ごとの仕様を、オブジェクトのメソッド・C.new・ブロックつきの呼び出しに広げる（BalasRuby 段階30）

## 背景

段階28 の `bin/balas add --by-spec` は、トップレベルの文ごとの仕様（`Step<i>`）を作り、`f(...)`・`x = f(...)`・`puts f(...)` の文だけは
呼び出しの仕様（`Call<i>`。`TopCall`）から `Step<i>` を自動で出した。クラスを使うプログラム（`s = Stack.new`、`s.push(1)`、
`puts s.pop`）や、ブロックを渡す呼び出し（`b.each { |x| ... }`、`each_below(3) { |i| ... }`）の文は、文の計算から手で書く必要があった
（段階28 の「次にやること」の1番目）。手で書く人が困るのは、オブジェクトのメソッドがメソッド表のどの名前で、どんな引数で呼ばれるか
（レシーバを1つ目の引数にした `C#f`、空のオブジェクトを渡す `C#initialize`、ブロックつきの `f&` と `frames` の積み方）を
意味論の定義から読み取ることで、これはプログラムが決まれば機械的に決まる。

## 決めたこと

- Lean（`lean/SpinelSem/SpecSupport.lean`）に足した補題（意味論・凍結した定理は変えない）:
  - `topStep_send`: `obj.f(args)` の `TopStep` を、レシーバ・引数の評価と `TopCall m ms "C#f" (レシーバ :: 引数)` から
  - `topStep_new`: `C.new(args)` の `TopStep` を、引数の評価と `TopCall m ms "C#initialize" (.obj "C" [] :: 引数)` から
  - `TopCallBlock`（ブロックつきの呼び出し1つの仕様。呼び出した側のローカル変数を `frames` に積み、文脈の `blk` にブロックを入れて
    `f&` を呼んだ結果）と、`topStep_callBlock`・`topStep_sendBlock`（`frames` を戻す計算 `callBlockO` は `rfl` で示す前提にする）
  - `topStep_assign`・`topStep_puts`: 任意の式の `TopStep` から `x = e`・`puts e` の `TopStep` を
  - どのメソッドを呼ぶかは `userTarget`・`userBlockTarget`（`Eval.lean`。`dispatchO`・`blockDispatchO` と同じ場合分けの関数で、
    意味論の定義には使わない）で `decide` し、`dispatchO_of_userTarget`・`blockDispatchO_of_userBlockTarget` で意味論とつなぐ
- `spinel-sem lean-steps` は、文の中の式が `f(...)`・`obj.f(...)`（レシーバがユーザー定義のクラスのオブジェクト）・`C.new(...)`・
  ブロックつきの `f(...) { ... }`・`obj.f(...) { ... }`（レシーバ・引数は状態を読むだけの式）なら呼び出しの形とし、呼ぶメソッドの名前・
  引数の値・ブロック・呼び出しそのものの結果を出す。ブロックつきの呼び出しの結果は、ブロックの `break`・`return` が外へ出る途中の形
  （`brkOut`・`retOut`）も項にする。項にできない結果なら、その文は手で書く文にする（以前はプログラム全体で止まっていた）
- `bin/balas` は、それらの文の `Call<i>`（`TopCall` か `TopCallBlock`）と、`Call<i>` から `Step<i>` を出す `step<i>_of_call` を作る。
  手で書く `call<i>` のひな形のコメントに、クラスのメソッドの仕様の形かブロックの仕様の書き方を添える。ブロックつきでだけ呼ぶ
  トップレベルのメソッドには、ブロックなしのメソッドの仕様のひな形を作らない
- `tests/balas_add/objects.rb`（値オブジェクトのクラス `Point` の `new`・`add`・`sum` と、ブロックつきの呼び出し）を
  `harness/balas_add_check.rb` に足し、ひな形ができることと、埋めた例（`tests/balas_add/BalasObjects.hand.lean`）で Lean と
  `bin/balas specs` が通ることを確かめる
- 手引き（`docs/balas-spec-guide.md`）に、クラスのメソッドの仕様の書き方（`point_new`・`point_sum`・`point_add`）と
  ブロックつきの呼び出しの仕様の書き方を足した

定理の対象のうち、この変更で呼び出しの仕様から `Step<i>` を自動で出せるようになった文は 20 個
（`Stack` の `Stack.new` と `s.push`・`puts s.pop` などの 12 個、`Bag` の `Bag.new`・`b.each { ... }` などの 6 個、
`SearchBreak` のブロックつきの呼び出し 2 個）。`Stack` はトップレベルの 15 文のうち、手で書くのが `s.push(2).push(3)` と
`puts s.pop == nil` の2文だけになった。

## 変えていないこと

- 意味論・凍結した定理・既存の定理の主張。既存の 34 対象の生成部分（`bin/balas specs` が検査）も変わらない
  （`f(...)` の文の生成はこれまでと同じ補題を使う）
- 信頼する基盤（docs/trust-boundary.md）

## 今回しないこと

- 入れ子の呼び出し（`s.push(2).push(3)`、`puts Fraction.new(1, 2).show`、`puts f(x) + 1`）。呼び出しを評価順に並べ、
  呼び出しごとの仕様をつなぐ形が要る
- Proc の `call`（`inc.call(5)`。ClosureCounter）と、組み込みのメソッドへのブロック（`xs.each { ... }`）の呼び出しの仕様
- 両モードで途中の状態が違うプログラムのモード別の文ごとの仕様
