# 2026-12-01 `&&`・`||`・`!`・複合代入・`case/when` を足す（BalasRuby 段階10）

段階9（Float の `%` と `round(n)`）までで、ふつうの Ruby を書くときに真っ先に足りなくなるのが論理演算子・`+=`・`case/when` だった
（「Ruby の文法と Lean での意味」対応表の「まだ入れていない文法」）。着手は 2026-12-01 に黒曜さんが「続きの作業を実施して」で承認した
（サブセットへの機能追加の承認を含む）。

CRuby 4.0.4 と固定した Spinel で、短絡評価（右辺の副作用と例外が起きないこと）、`and`・`or`・`not`、truthy の判定、
`x ||= e`・`x &&= e`、インスタンス変数・`attr_accessor`・配列の要素への `op=`、多態な主語（nil・Float・true・String）の `case/when` を試し、
すべて一致することを確かめた（`tests/programs/logic_ops.rb`・`case_when.rb`・`op_assign.rb`）。

## 決めたこと

1. **`a && b`・`a || b`（`and`・`or`）は意味論の新しい形 `Expr.andOp`・`Expr.orOp`**。a を評価し、
   `&&` は truthy なら b の値・そうでなければ a の値、`||` は truthy なら a の値・そうでなければ b の値。使わない側は評価しない。
   Ruby では `&&` はメソッドではないので、読み替えではなくそのまま形にした。翻訳先は `andM`・`orM`（`RubyM.lean`）
2. **`!e`（`not e`）は `Expr.notOp`**。truthy なら false、そうでなければ true。Ruby では `BasicObject#!` の呼び出しだが、
   BalasRuby のクラスは `!` を定義できない（メソッド名は `[a-z_]...[?!]?` の形だけ）ので、いつもこの意味になる。翻訳先は `notM`
3. **`case s when p, ... then b ... else e end` は `Expr.caseWhen`**（主語・when ごとのパターンの並び・本体の並び）。
   - パターンは **Integer と String のリテラルだけ**（`CasePat`）。`Integer#===` と `String#===` は `==` の別名なので、照合は `evalBinOp .eq pat v`
     （`Integer` と `Float` は値で比べ、型が違えば false。CRuby の `int_equal` → `num_equal` も、BalasRuby の値では false になる）
   - 主語を1回だけ評価し、上の when から順に、パターンを左から評価して照合する（`patsMatch`・`caseSelect`）。最初に合った when の本体を評価する。
     どれも合わなければ else の本体（else がなければ nil）。本体の並びは「when ごとの本体 ＋ else の本体」で、選んだ番号の本体を評価する（`pickBody`）
   - 一時変数に主語を入れる読み替えは採らなかった（環境に見えない変数が増え、`x = case ...` を読める Lean のコードにできない）
   - 翻訳先は `caseM v arms bodies`。本体の並びは `denoteList` で翻訳し、`pickM` で選ぶ
   - Spinel モードで int64 の外のパターンのリテラルは、ふつうのリテラルと同じく意味論の対象外（`case_big_pattern.rb`）
4. **複合代入は `harness/ast.rb` が Ruby の定義どおりに読み替える**（意味論に新しい形は足さない）
   - `x op= e` → `x = x op e`、`x ||= e` → `x || (x = e)`、`x &&= e` → `x && (x = e)`（ローカル変数・Proc にとらえられる変数・インスタンス変数。
     変数の読み出しは副作用がないので、読み替えても評価の順番は同じ）。`op` は `+ - * / %`
   - `a[i] op= e` → `a[i] = a[i] op e`、`o.x op= e` → `o.x = o.x op e`。**レシーバと添字がローカル変数・`self`・int64 の中の Integer のリテラルのときだけ**
     （読み替えで2回評価しても観測できる違いがない形）。値は代入した値で、`Array#[]=` と `attr_writer` の値と同じ
   - `a[i] ||= e` など、ほかの形は読まない（`Unsupported`）
   - 読み替えは信頼する基盤（`harness/ast.rb`）に入る。`docs/trust-boundary.md` に書いた
5. **一般の定理 `DenoteCorrect` / `RunDenoteCorrect`（凍結済み）は主張を変えずに、新しい形まで証明を延ばした**（`DenoteProof.lean`）。
   `eval_of_denote_open` に本体の並びについての `eval_of_denote_openList` を相互再帰で足した。`Correct.lean` の主張の文面は変えていない（全称の主張は強めの方向）

## 外したもの（理由）

- `case` のパターンに式・範囲（`1..5`）・クラス（`Integer`）・配列・正規表現・splat を書くこと（`===` が `==` でなくなる。Range・Class は値にもない）
- 主語のない `case`（`case when c then ...`）、`case/in`（パターンマッチ）
- `**=`・`<<=`・`&=`・`|=` など、`+ - * / %` 以外の複合代入（意味論に演算子がない）
- `a[i] ||= e`・`o.x ||= e`、レシーバや添字が式の `op=`（読み替えると2回評価してしまう）
- `unless`/`while` の修飾子形など、ほかの文法（必要になったら足す）

## 目標プログラムと定理（`LogicExamples.lean`）

`tests/programs/calendar.rb`: うるう年 `leap?(y)`（`&&` と `||`）、平年 `common_year?(y)`（`!`）、月の日数 `days_in_month(y, m)`
（Integer のパターンを並べた `case/when`）、通算日 `day_of_year(y, m, d)`（while と `+=`）、母音の数 `count_vowels(s)`（String のパターンの `case/when` と `+=`）。

- `leap_call`: 0 以上のどんな y でも、`leap?(y)` は `leapSpec y = (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0` を返す（両モード）
- `common_year_call`: `common_year?(y)` は `!leapSpec y`
- `days_call`: どんな y・m でも `days_in_month(y, m)` は `daysSpec y m`（1〜12 月以外は 0）
- `day_of_year_call`: `day_of_year(y, m, d)` は `d + daysBefore y m`（Spinel モードでは d + 31m ≤ int64Max）
- `count_vowels_call`: どんな文字列 s でも `count_vowels(s)` は `vowelCount s`（s の中の a・e・i・o・u の数。Spinel モードでは長さが int64 に収まる）
- `calendar_rb_program` / `calendar_rb_output`: ファイル全体の出力（両モード）。値は仕様から計算したもの

補題は `LogicLemmas.lean`（`andM_run`・`orM_run`・`caseM_run`、`patsMatch_int_int`・`patsMatch_str_str`、`caseSelect_cons`、`bindO_ite` などを `rubym` に登録）。

## 差分テスト

- テストプログラム: `logic_ops.rb`・`case_when.rb`・`op_assign.rb`・`op_assign_overflow.rb`（`+=` のあふれ。`known-diff: spinel-int64-overflow`）・
  `case_big_pattern.rb`（`lean-out-of-model: spinel`）と目標プログラム `calendar.rb`
- ランダム差分テスト（`harness/fuzz_gen.rb`）: 真偽値の `&&`・`||`・`!`、Integer の `&&`・`||`、`case/when`（-2..5 のパターン。主語の半分は `% 5`）、
  トップレベルとブロックの本体の `x op= e` を作る。2026-12-01 にシード 10・11 の 800 本で、新しい分類は出なかった
  （`spinel-compile-error` が 7 本出たが、ブロックなしで `yield` するメソッドを呼ぶ形で、段階10の前の生成器でも同じシードで同じくらい出る既知のもの）
- Spinel との差は見つからなかった（`reports/` への下書きなし）
