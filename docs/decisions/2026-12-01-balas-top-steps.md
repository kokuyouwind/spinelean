# 2026-12-01 bin/balas add --by-spec がトップレベルの文ごとの仕様と証明のひな形を作る（BalasRuby 段階28）

## 背景

段階27 の `--by-spec` は、トップレベルが `def` と `puts f(リテラル, ...)` だけのプログラムに限って、呼び出しの仕様（`CallSpecs`）と
ひな形を作る。定理の対象 33 件のうち、この形は 10 件だけで、残りはトップレベルに変数への代入（配列など）・ループ・クラスの定義・
ブロックつきの呼び出しなどがあり、全体の出力の主張だけができて、証明は最初から手で書くしかなかった。

手で書く人が困るのは、トップレベルの途中の状態（ローカル変数・ヒープの中身・それまでの出力）を自分で組み立てることと、
それをトップレベル全体の実行（`denoteTop`）につなぐこと。どちらもプログラムが決まれば機械的に作れる。

## 決めたこと

- Lean（`lean/SpinelSem/SpecSupport.lean`）に、トップレベルの文1つの仕様 `TopStep m ms e st r`（十分大きな深さ `k` で
  `denote (table ms k) e {mode := m, fuel := k} st = r`）と、呼び出し1つの仕様 `TopCall m ms f vs st r` を足した。補題:
  - `topStep_of_eval`: fuel `F` の評価器の結果が `r` なら `TopStep`（`denote_of_eval` から）。比較は `outcomeBeqNP`（Bool。`decide +kernel` で計算する。
    ヒープの Proc は本体の式を比べられないので false）と、その健全性 `eq_of_outcomeBeqNP`
  - `topStep_call`・`topStep_assign_call`・`topStep_puts_call`: `f(args)`・`x = f(args)`・`puts f(args)` の文の `TopStep` を、
    引数の評価（`denoteArgs`）と `TopCall` から出す
  - `denoteTop_drop_step`・`denoteTop_drop_error`・`denoteTop_drop_end`・`program_output_of_top`: 文ごとの仕様をつないで、
    `runDenote_correct` で全体の出力（`runProgram`）にする
- `spinel-sem lean-steps <mode> <fuel>` を足した。定義（`def`・`class`）の後にトップレベルの式の文が続くプログラムで、文を1つずつ
  `denote` で実行し、文ごとの前後の状態・結果、評価器で同じ結果になる fuel、文の種類を Lean の項・JSON で出す。文の種類は
  - `eval`: 深さ 0 の呼び出し先（呼べば fuel 切れ）でも同じ結果になる＝メソッドを呼ばない文。状態に Proc がなければ自動で証明する
  - `call`: `f(...)`・`x = f(...)`・`puts f(...)` で、引数が変数・リテラル・配列やハッシュのリテラル（状態を読むだけで fuel にもメソッド表にもよらない）
  - `hand`: それ以外
- `bin/balas spec/add --by-spec` は、段階27 の形でなく、両モードで結果と途中の状態が同じなら、生成部分に `methods`、状態 `st<i>`、
  `Step<i>`・`Call<i>`、自動で証明した `step<i>`（`eval`）・`step<i>_of_call`（`call`）、`program_output_of_steps`
  （`eval` 以外の `Step<i>` を仮定に取り、`ProgramOutput` を示す）を作る。手で書く部分のひな形は、メソッドの仕様（段階27 と同じ。
  引数の型は呼び出しの引数から決め、番地などは `Value`）、`call<i>`、`step<i>`（`hand`）、`program_output`。
  評価器で同じ結果になる fuel が分かる文には、ひな形のコメントに「軽い文なら評価器で示してよい」1行を添える。
- 段階27 の形（`CallSpecs`）が作れるプログラムは、これまでどおりそちらを作る（既存の生成部分は変わらない）。
- `harness/balas_add_check.rb` に、`tests/balas_add/steps.rb`（配列の代入・メソッドを呼ばない文・代入と puts の呼び出し・
  呼び出しの形でない文）を `--by-spec` で add してひな形ができ、埋めた例（`tests/balas_add/BalasSteps.hand.lean`）に置き換えると
  Lean と `bin/balas specs` が通ることを足した。

対象 33 件で `--by-spec` のひな形を作ると、段階27 の形が 10 件、文ごとの仕様が 21 件（文 182 個のうち自動で証明 29、
呼び出しの仕様から 78、手で書く 75）、作れないのが 2 件（float_round_digits15.rb は Spinel モードで意味論の対象外、
proc_return_guard.rb は最後の文が proc の外まで出た return で止まる）。31 件すべてで、生成部分とひな形（`sorry` つき）が
Lean を通ることを確かめた（作業中の一時的な確認。`make check` には入れていない）。

## 変えていないこと

- 意味論・凍結した定理・既存の定理の主張。既存の 33 対象の生成部分（`bin/balas specs` が検査）も変わらない。
- 信頼する基盤。`spinel-sem lean-steps` は項と fuel を決めるだけで、間違っていれば Lean の証明が通らない（docs/trust-boundary.md）。

## 今回しないこと

- 両モードで途中の状態が違うプログラム（モードごとの `Step<i>` を作る）。
- オブジェクトのメソッド呼び出し `obj.f(...)`（Stack・Bag など。いまは手で書く `step<i>`）と、ブロックつきの呼び出しの呼び出しの仕様。
- Proc を含む状態の自動の証明（`Expr` の比較が要る）。
- 定義がトップレベルの文の間にあるプログラム。
