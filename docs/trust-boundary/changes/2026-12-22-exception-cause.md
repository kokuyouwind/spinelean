# 例外の cause・`$!`・引数のない raise と、x.class の値

docs/decisions/2026-12-22-exception-cause.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ExceptionCauseMessage.cause_message_call`** | `cause_message(s)`（ArgumentError を TypeError に包んで投げ直し、`e.cause.message` を返す）は、どの String s と `$!` でも s を返し、状態は `$!` も含めて呼び出しの前と同じ |
| **`evalSend_catch`**・**`evalSend_catch_cause`**・**`evalSend_catch_catch`** | 捕まえた例外の `cause` は、捕まえたときの `$!`。もう一度捕まえても変わらない |
| **`evalSend_raise_cause`**・**`evalSend_raise_cause_err`** | `raise C, m, cause: x` が起こす例外と、x が例外でも nil でもないときの TypeError |
| `evalSend_catch_message`・`evalSend_catch_class`・`evalSend_catch_result`・`evalSend_new_cause`・`evalSend_new_backtrace`・`evalSend_again`・`evalSend_again_nil`・`evalSend_catch_nil`・`evalSend_excMark_cause` | 印がメッセージ・クラス・`result` を変えないことと、`new`・引数のない `raise` の値 |
| `evalSend_class`・`classVal_inj` | `x.class` の値と、クラスの値が等しいのは名前が等しいとき |
| `Errinfo`・`Errinfo.set`・`dispatch_errinfo_get`・`dispatch_errinfo_set` ほか（`ErrinfoLemmas.lean`） | `$!` を読む・書くプログラムのメソッドの仕様を示すための補題 |

## 主張の変更

凍結した主張は変えていない。

`objEq_exc_msg`（同じクラスでメッセージの違う例外の `==` は false）に前提 `c ≠ "UncaughtThrowError"` を足した。弱める変更にあたる。

- 前: `(h : m ≠ n) : objEq (.exc c m r) (.exc c n q) = .ok false`
- 後: `(h : m ≠ n) (hc : c ≠ "UncaughtThrowError") : objEq (.exc c m r) (.exc c n q) = .ok false`
- 理由: `UncaughtThrowError` のメッセージはタグを入れて作るが、CRuby の `==` は入れる前の書式を比べるので、タグだけ違うものどうしは
  メッセージが違っても false とは決まらない。前の主張は CRuby と違う結果を述べていた

## 意味論の範囲

`cause`、`$!`、引数のない `raise`、`cause:` つきの `raise`、まだ `raise` していない例外の `backtrace`・`backtrace_locations`、`x.class` の値が
意味論の中に入った。数でない値との演算・比較の TypeError・ArgumentError のメッセージが、`nil`・`true`・`false`・Float を CRuby と同じに
書くようになった（以前は意味論の誤り）。`UncaughtThrowError` どうしの `==` は対象外になった。
`rescueO` は、クラスの並びに印 `passJumpClass` のある節（`harness/ast.rb` が `$!` を戻すために足すもの）では proc の `break`・`return` を
通す。印は利用者の書いた節にはつかない。

## 信頼する基盤

`harness/ast.rb` が `$!`・引数のない `raise`・`cause` を、節の変数か、隠れた定数 `$!` を更新する式に読み替えるようにした。
rescue・ensure・`loop` のある式を書き換えるのは `cause` などを使うプログラムだけで、ほかのプログラムの AST は変わらない。読み替えは
`harness/exc_cause_check.rb` のランダムな差分テストで確かめる。
