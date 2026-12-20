# 0.2.0 の前に、make coverage が見つけた意味論の誤りを直す（2026-12-20）

ユーザーの判断（2026-12-20）: 0.2.0 は、2026-12-19 の `make coverage` が見つけた 18 件の不一致（Spinel のテストで、CRuby と Spinel は
一致し、意味論だけが期待する出力と違うもの）を直してから出す。基準は CRuby 4.0.4（range.c・numeric.c・rational.c）。

## 分けると

| 原因 | 件数 | 直し方 |
| --- | ---: | --- |
| 計測の比べ方（行末の `\r`） | 3 | `harness/coverage.rb` |
| 複合代入 `x op= e` を `op_call` に読まない | 4 | `harness/ast.rb` |
| nil の NoMethodError・KeyError のメッセージ | 3 | 意味論 |
| Integer・Float のメソッドに Rational・Complex を渡す | 3 | 意味論 |
| Range#bsearch（Float の Range、端のない Range） | 5 | 意味論 |

（`range_boxed_step_bsearch.rb` は bsearch とメッセージの両方。件数は主な原因で数えた）

## 決めたこと

- **計測**: `issue_3298.rb`・`issue_3306_*.rb`・`issue_3326_*.rb` は `"\r\n"` を書くが、`*.rb.expected` は行末の `\r` が落ちている。
  Spinel の Makefile も `sed 's/\r$//'` で両方の `\r` を落としてから比べるので、`harness/coverage.rb` も Spinel のテストでは同じ比べ方にする。
  意味論の出力は CRuby と同じだった
- **複合代入**: `harness/ast.rb` は、Rational・Complex・Set・Time を使うプログラム（と Comparable を include するクラスのあるプログラム）で
  二項演算子を `op_call`（左辺のメソッド）に読むが、`x += e` などの複合代入は `binop` のままだった。`x op= e` の `x op e` も二項演算と
  同じ形に読む（`binop_node` にまとめた）。Rational・Time の `+=` が NoMethodError だったのが直る
- **メッセージ**: CRuby 4.0 の NoMethodError は、nil・true・false の受け手を `for nil` のように値の名前で書く（`for an instance of NilClass`
  ではない）。二項演算と `-x` のメッセージを `Value.noMethodRecv` で作る。Hash#fetch の KeyError は nil のキーを `nil` と書く
  （`to_s` の空文字列ではなく `inspect`）
- **Rational・Complex の引数**: CRuby は Integer・Float の `===`・`**`・`fdiv`・`div` に Rational・Complex を渡すと、相手の `coerce` で
  揃えてから計算する。`binopD` は二項演算子しか見ないので、`evalSend` の Integer・Float の場合に `numObjArgE?` を足し、値オブジェクトの
  分子・分母を読んで同じ値を計算する: `===` は `相手 == 自分`（`case`/`when` の Integer のリテラルも同じ）、`n.fdiv(r)` は
  `Rational(n, 1).fdiv(r)`（r が 0 なら `n.to_f / 0.0`）、`n.div(r)` は `(n / r).floor`、`x ** r` は分母が 1 でなければ
  `x.to_f ** r.to_f`。Rational を返す場合（`2 ** 2r`、0・1 の累乗）と Complex の指数は意味論の対象外にした
- **Time の Float**: `t + f`・`t - f`（f は Float）は、f の正確な値がナノ秒の整数倍のときだけ値にする（CRuby は正確な Rational を足し、
  Spinel は `sp_time_shift_ns` でナノ秒に切り捨てるので、そのときだけ一致する）。ほかは意味論の対象外
- **bsearch**: `rangeBsearchE` を range.c の `range_bsearch` の分岐どおりに書き直した。両端が Integer なら今までどおり（fixnum なら
  `BSEARCH_FIXNUM`、そうでなければ `bsearch_integer_range`）。端の一方が Float なら、端を `double_as_int64`（|d| のビット列、負なら符号を
  変える。書かれていない端は ∓∞）で整数にして `BSEARCH` し、真ん中を `int64_as_double_to_num` で Float に戻してブロックに渡す
  （内部のメソッド `nil.%f_to_i64`・`nil.%i64_to_f`）。今までは Float の端をそのまま Integer の手順で半分にしていたので、`(0.0..10.0)` の
  `x >= 4.0` が 4.25 になっていた。始まりが Integer で終わりがない Range は、`始まり + 1, 2, 4, …` を調べて左へ進むことになったら
  そこまでを探す（`(..n)` はその逆）。ほかの Range は CRuby と同じ TypeError（`can't do binary search for String`）

## 残したもの（意味論の対象外のまま）

- `celled_op_assign_types.rb`: `def each(&b) = @a.each(&b)`（組み込みのメソッドに Proc を `&` で渡す）
- `integer_rational_complex_ops.rb`: `3 ** Complex(0, 1)`（Complex の指数）
- `range_boxed_step_bsearch.rb`: `nil.step` など、NilClass にないメソッドの呼び出し（メッセージの形を決めていない）

どれも CRuby と違う値を出すのではなく、意味論の対象外として知らせる。

## Spinel との差

`case Rational(3, 1) when 3` は Spinel が生成した C のコンパイルに失敗し、`2 === Complex(2, 0)` は NoMethodError になる。下書き
`reports/2026-12-20-case-when-rational-subject.md`（束 T71・優先度 B）、回帰テスト `tests/programs/case_when_rational_spinel_bugs.rb`。
