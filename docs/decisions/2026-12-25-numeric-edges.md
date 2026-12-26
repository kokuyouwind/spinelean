# 数や nil に、数でない値や Rational・Complex を渡す呼び出し（2026-12-25）

[2026-12-24-out-of-model.md](2026-12-24-out-of-model.md) の続き。Rational・Complex、nil・true・false への呼び出し、Float のメソッドで
対象外になっていた Spinel のテストのうち、意味論（`Eval.lean`）を直して読めるもの。

## 1. 足したもの

| 形 | いま |
| --- | --- |
| `2.5 <=> x` | x が文字列・nil・Symbol・配列などなら nil。Rational は Float にして比べる |
| `1 <=> Complex(a, b)`（a と b は Integer） | b が 0 なら a と比べ、ほかは nil |
| `n.ceildiv(r)`（r は Rational） | `-(-n / r).floor` |
| `2.5.floor("1")`・`5.round(nil)` など | `numToLongE`（整数への変換）と同じ TypeError |
| `n.step(lim, s) { }` の引数が数でないとき | 幅、終わりの順に確かめて、CRuby と同じ TypeError・ArgumentError |
| `nil.dup`・`true.clone`・`x.nil?` | 自分自身。`nil?` は、`nil?` を定義したクラスがファイルにあるときも、ほかの値で決まる |
| `nil.to_s(1)`・`true.inspect(1)` | ArgumentError |
| `"ab".each_slice(2) { }` のように、String にないメソッドにブロックを渡す | NoMethodError |

Float と、`infinite?`・`coerce` を尋ねることのあるオブジェクトの `<=>` は、対象外のまま。

## 2. 直した誤り

- `Rational(5, 2).floor(nil)`・`round(nil)` は、引数なしと同じ値になっていた。正しくは TypeError `not an integer`。
  引数なしの印を、nil でなく別の値にした

## 3. 確かめ方

- `harness/numeric_edge_check.rb`（`make check` の `numeric-edge-check`）: 上の形を乱数で組み合わせ、CRuby・Spinel・意味論を比べる。
  この検査で、幅が 0 で終わりも数でない `step` の例外の順の誤りを見つけて直した
- `tests/programs/numeric_edge_calls.rb`・`meter_status.rb`
- 対象にした Spinel のテスト 100 本のうち、一致は 43 本から 64 本になった（2026-12-25-numeric-conversions.md の分を含む）。
  違う結果になったものはない

`1.0.step("1", 0.0) { }` は、CRuby では幅の ArgumentError、Spinel では終わりの TypeError になる。意味論は CRuby に合わせた。

## 4. 残り

- `n ** Complex`・`n.fdiv(Complex)`・`Rational` を返す `n ** Rational`
- `x.rationalize(Complex)`、2^53 を超える Integer の `fdiv`、Float の引数の `ceildiv`
- `x.step` の引数が Time・Rational・Complex のとき
