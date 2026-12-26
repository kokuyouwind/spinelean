# US-ASCII の文字列の `:turkic`、壊れた UTF-8 の `lstrip`、標準出力の `Integer`

docs/decisions/2026-12-25-us-ascii-turkic.md

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

- ASCII だけの Symbol の `upcase(:turkic)` などは、`:turkic` のない形と同じ（前は変換していた）
- UTF-8 とも US-ASCII とも言い切れない ASCII だけの String の `:turkic` は、結果が変わるなら CRuby モードで対象外（前は UTF-8 として変換していた）
- 壊れた UTF-8 の String の `lstrip`・`strip` に文字の集合を渡した形の ArgumentError
- `Rational#round(digits, half:)` の桁が Integer でないときの TypeError
- 桁数を Float で渡す `Float#ceil`・`floor`・`round`・`truncate` は、int64 に収まらなくても正確な値。桁数が Integer の 0 なら、収まらない結果は Spinel モードで
  対象外（前は RangeError。桁数が変数のとき Spinel は値を返す）
- `Marshal.load` の `l` の符号のバイトは、`-` のほかをすべて正と読む
- `Integer($stdout)`・`Integer($stderr)` は、CRuby モードで番号、Spinel モードで TypeError

テストは turkic_ascii_string.rb、lstrip_set_broken_utf8.rb、integer_of_stdout.rb、rational_round_digits_type.rb、float_round_float_digits.rb、
float_round_zero_digits_big.rb、marshal_load_big_sign.rb、format_big_integer.rb、range_first_arity.rb。

## 信頼する基盤

- `harness/ast.rb` が、`upcase(opt)` などの受け手が UTF-8 だと作り方から言い切れないとき、引数を `%case_opt` に通す
