# 大きい Rational・無限大や NaN の Complex・数でない相手（2026-12-24）

## 決めたこと

[2026-12-24-value-ops](2026-12-24-value-ops.md) の後で、読めるのに意味論の対象外で止まる Spinel のテストは 1,773 本ある。
このうち「大きい Rational と、部分が無限大や NaN の Complex」の 45 本を中心に、`Eval.lean` を変えて減らした。

| 形 | 前 | 後 |
| --- | --- | --- |
| Rational の四則・`<=>`・`round`（Spinel モード） | 分子の絶対値か分母が 2^31 以上なら対象外 | 約分した結果の分子の絶対値と分母が 2^63 未満なら値が決まる。Spinel は途中の値を 128 ビットで計算する |
| `r.div(1.5)`・`r.fdiv(x)`・`r.remainder(Float::INFINITY)` | 対象外か、最後の桁が Spinel と違う | CRuby の `num_div`・`nurat_fdiv`・`num_remainder` と同じ。Spinel モードの `fdiv` は `to_f / to_f` |
| `r + nil`・`r.divmod("x")` | 対象外 | TypeError（`nil can't be coerced into Rational`） |
| `Rational(nil)`・`Complex(:a)`・`Rational([1], 2, exception: false)` | 対象外 | CRuby と同じ例外か nil。読む前の書き換え（`FillPass`・`BuiltinKeywordPass`）が足す定義で決める |
| `Complex(1, Float::INFINITY)` | 作ると対象外 | 作れる。表示・足し算・引き算・`abs`・`finite?`・`infinite?` が決まる |
| `Math.sqrt(Rational(9, 4))` | 対象外 | `to_f` してから計算する |
| `case r when Rational(1, 2)` | 対象外 | `===` は `==` と同じ |
| 凍結したオブジェクトのメソッドの中の `defined?(@a)` | `dangling reference` の対象外 | 凍結していないときと同じ |
| 閉じて空になった Queue の `q.pop(true)` | nil（誤り） | ThreadError（`queue empty`）。CRuby も Spinel も、閉じているかより先に `non_block` を見る |
| 凍結した配列にブロックつきで `update`、凍結した Hash に `map!` | FrozenError（誤り） | NoMethodError。凍結は、受け手のクラスがそのメソッドを持つときだけ調べる |
| Hash に `map!`、配列に `transform_values!`（ブロックつき） | 対象外 | NoMethodError。ブロックのない呼び出しと同じく、CRuby のメソッドの表で決める |
| `nil.each { … }` など、ないメソッドのブロックつきの呼び出し | 対象外 | NoMethodError。nil でない値の `each` だけは対象外のまま（`Set.new(5)` の本体も呼び、CRuby では ArgumentError になる） |
| `[1].to_set(5)`・`[1].each_entry(5)`・`[1].each_with_index(5)`・`"a".each_line(1, 2)`・`[1].detect(1, 2)` | 引数の数の ArgumentError（誤り） | 対象外。CRuby は `5.new` の NoMethodError と、回すまで例外にならない Enumerator |
| `(-Float::INFINITY).rationalize` | FloatDomainError の文が `-Infinity`（誤り） | `Infinity`。負の数を正にしてから計算する |
| `"abc".include?(s)`・`"a".ljust(4, s)` など、書き換えできない String のメソッドに渡した、書き換えできる String `s` | 対象外 | `s` のいまの中身を渡したときと同じ（`strArgRefs`）。受け手が書き換えできるときは、前からこうしていた |
| `Integer("1f", -2**31)`・`Integer("1f", 2**31)` | `invalid radix 2147483648`（誤り） | CRuby は C の `int` に変換するので、前者は `invalid radix -2147483648`、後者は RangeError。`exception: false` でも RangeError になる。Spinel は `long` に収まれば変換できる |

Rational の計算は、Integer の内部のメソッド `n.%rat(op, d, n2, d2)` 1つにまとめた（`ratOpE`）。分数を正確に計算し、約分した結果が
モードの範囲に入るかだけを見る。前は、かけ算や足し算を1つずつ Integer の演算で書いていて、途中の値の大きさも調べていた。

CRuby にない `Rational#pow` の定義を消した。

## 対象外のままの形

- Spinel モードで、結果の分子の絶対値か分母が 2^63 以上の Rational。Spinel は RangeError にするときと値が変わるときがある
- 部分が無限大か NaN の Complex どうしの `*` と、`/`・`**`・`arg`。`complex.c` は `safe_mul` などの別の規則で計算する
- Spinel モードの Complex と、数でない相手の計算。Spinel は、相手の型がコンパイルのときに決まらないと別の例外にする
- `Complex(:a, nil)`・`Complex(:a, "x")`。Spinel が先に調べる引数が CRuby と違う
- 相手が Range か自作のクラスのオブジェクトの計算と、`Rational#coerce` に数でない値を渡す形

## 結果

| | 前 | 後 |
| --- | --- | --- |
| 一致 | 1,439 | 1,567 |
| 対象外で止まる | 1,992 | 1,886 |
| 不一致 | 1 | 0 |

この変更の直前の main で読めないか、対象外で止まるか、`Rational` などを使う Spinel のテスト 11,775 本を、変更の前後で比べた。上の 1,773 本を数えた後に、
読めるテストが増えている。「後」には、一緒に入れた [boundary-ints](2026-12-24-boundary-ints.md) と
[regexp-unicode](2026-12-25-regexp-unicode.md) の分も入っている。この変更だけでは 64 本が新しく一致した。
一致していたものの悪化は 0 本。
ほかの、前から一致していたテスト 5,146 本も流し直した。変更の前後とも時間の上限（20 秒）に近い2本を除いて、全部が一致のまま。

## 残り

| 理由 | 本数 |
| --- | --- |
| 同一性を持たない String の `frozen?`（1本ずつ理由が違う） | 49 |
| 端がオブジェクト・Symbol・Time か、両方 nil の Range | 47 |
| `equal?`（1本ずつ理由が違う） | 44 |
| リテラルや、ブロックから返った String への `<<`（1本ずつ理由が違う） | 41 |
| Spinel モードで 2^63 以上の Rational・Complex の部分 | 38 |
| `while` の中の、範囲を越える整数 | 21 |
| ASCII だけの String の `encoding` | 21 |
| `&b` を受け取らないメソッドに `&` で渡す Proc | 20 |

## 確かめ方

- `harness/rational_operands_check.rb`（`make check` の `rational-operands-check`）: ランダムな式を CRuby・Spinel・意味論で比べる。シード6つで不一致なし
- `tests/programs/` の `rational_operands.rb`・`complex_nonfinite.rb`・`ratio_of.rb`・`frozen_defined_ivar.rb`・`queue_pop_closed.rb`・`frozen_missing_method.rb`・`rationalize_infinity.rb`・`missing_block_methods.rb`・`string_ref_args.rb`
- `harness/boundary_int_check.rb`: 基数（`Integer(s, b)`・`to_i(b)`・`to_s(b)`・`digits(b)`）の境界値の式 177 個を足した
- 仕様: `lean/SpinelSem/Specs/RatioOf.lean`

## 見つけた Spinel の違い

- `Rational#fdiv` は最後の桁が CRuby と違うことがある。`(self / o).to_f` ではなく `to_f / o.to_f` を計算している
- 型がコンパイルのときに決まらない値を Complex に足すと、TypeError の文が `can't convert nil into Float` になる
- `Complex(:a, nil)` と `Complex(:a, "x")` の例外が CRuby と違う
- `Rational#coerce` と、Range を渡す `Rational#divmod` は NoMethodError になる
- 配列に `transform_values!`・`transform_keys!` をブロックつきで呼んでも NoMethodError にならない
