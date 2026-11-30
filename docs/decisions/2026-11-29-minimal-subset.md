# 2026-11-29 最小の意味論（関数型サブセット）と Integer の2モード

## 決めたこと

### サブセット

`lean/SpinelSem/Syntax.lean` に入れる構文:

- Integer リテラル、`true` / `false`、`nil`
- ローカル変数の参照と代入（`x = e`）、文の並び
- `if` / `elsif` / `else` / `unless`（`else` なしは nil）
- 組み込みの二項演算 `+ - * / % < <= > >= == !=` と単項 `-`
- トップレベルのメソッド定義（必須引数のみ）とレシーバなしの呼び出し（再帰を含む）
- `puts`（値は nil、出力は状態に積む）

入れないもの（必要になったら別の判断として記録する）: ループ、破壊的変更、例外の捕捉、ブロック、
Struct / Array / String、`case`、`&&` / `||` / `!`、演算子メソッドの再定義、メソッド内の `def`。

Ruby の演算子はメソッド呼び出しだが、再定義をサブセットから外したので組み込み演算として扱う。

### 評価器

fuel 付きの big-step 評価器（`eval` と `evalArgs` の相互再帰。fuel で構造的に停止）。
状態はローカル変数の環境と stdout の行。例外で止まってもそれまでの出力は残す
（CRuby も Spinel も、例外の前に出した行は出力される）。

失敗は3種類に分ける:

- `exc cls msg`: Ruby の例外（比較するのはクラスだけ）
- `outOfFuel`: fuel 切れ
- `outOfModel`: そのモードではプログラムの挙動を定めない。推測で埋めないための逃げ道で、
  テストプログラム集では `# lean-out-of-model: spinel` 注釈で明示したものだけ許す

### Integer の2モード（`IntMode`）

- `cruby`: 多倍長（Lean の `Int`）
- `spinel`: 符号付き64bit。`+ - * / %` と単項 `-` の**結果**が int64 の範囲外なら
  `RangeError`（`integer overflow in <op>`）。`/` と `%` は両モードとも床除算（`Int.fdiv` / `Int.fmod`）、
  0 での除算は `ZeroDivisionError`

Spinel 2026.10.25（2814693f6）で確かめたこと:

- `-7 / 2 = -4`、`-7 % 2 = 1` など、床除算は CRuby と同じ（`tests/programs/div_floor.rb`）
- `int64 の最小値 / -1` は `integer overflow in /` の RangeError（`tests/programs/div_overflow.rb`）
- 例外の前の出力は残る（`tests/programs/overflow_after_output.rb`、`tests/programs/zero_div.rb`）

### Spinel モードの意味論の対象外

Spinel のデフォルト（`--int-overflow=raise`）は、単純な「int64 + RangeError」ではない
（`/opt/spinel/docs/int-overflow.md`）:

1. **int64 を超える整数リテラルは Bignum になる。** `9223372036854775808` を書くと CRuby と同じ値が出る。
   このサブセットで int64 外の値が生まれるのはリテラルだけなので、Spinel モードではリテラルが範囲外なら
   `outOfModel` にする（`tests/programs/big_literal.rb`）
2. **「明らかに増える」ローカル変数（`q = q * k` のような累積）は自動で Bignum に昇格する。**
   ループのないこのサブセットでは、直線的な `x = x * x` やメソッド内の再代入、再帰の累積引数で
   昇格が起きないことを確かめた（いずれも RangeError）。ループを足すときは必ず再検討する

## 理由

- 「CRuby と Spinel で一致する」定理は、値が int64 に収まることを前提に置く形になる。
  その土台として、両モードを1つの評価器のパラメータにした
  （補題 `IntMode.check_spinel_eq_cruby`、`evalLit_spinel_eq_cruby`）
- Spinel の Bignum 昇格は静的な型推論に依存するので、値だけを見る意味論では正確に表せない。
  近似で埋めずに意味論の対象外と明示するほうが、差分テストの結果を信頼できる
