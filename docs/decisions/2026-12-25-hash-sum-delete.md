# Hash の sum のブロックの中で組を消す形（2026-12-25）

Rational などを使うファイルでは、`sum` を1つずつ足す関数に書き換える（`harness/source_rewrite_value_ops.rb`、docs/decisions/2026-12-24-value-ops.md）。
この関数は Hash を先に配列に写していたので、ブロックが `h.delete(v)` で消した、まだ渡していない組の値も足していた。

```ruby
def total(h) = h.sum { |k, v| h.delete(v); k }
half = Rational(1, 2)
p total({1 => 2, 2 => 1, 3 => 4, 4 => 3}) # CRuby は 4、意味論は 10 だった
```

- ブロックがあるときは、Hash をそのまま `each` で回す。回している間に組を足したときの RuntimeError も CRuby と同じになる
- ブロックがないときも、配列に写さずに回す。途中で動くファイルのコードは要素の `+` だけなので、値は変わらない
- `harness/rewrite_mix_check.rb` の2本をつなげる検査（`--seed 5631 --joined 1000`）が見つけた。もとの形を FIXED に足した
- 前からあった誤り。`sum` の出てくるプログラム 1,480 本のうち読み方が変わったのは 122 本で、結果の種類が変わったものはなかった

## coerce を持つクラスがあるときの sum

`coerce` を定義したファイルの `sum` は、別の関数に書き換える（`harness/source_rewrite_coerce.rb`）。同じ検査の新しい種（`--seed 61233`）で、次の2つの誤りが見つかり、直した。

- 数でない値が出ると、CRuby はそれまでの誤差の補正を捨てる。`[0.1, 0.2, 0.3, box].sum` で `box` の `coerce` に渡るのは 0.6000000000000001 で、意味論は 0.6 だった
- Array でないもの（Hash・Range）の `sum(-0.0)` は、足す値がなくても 0.0 になる。意味論は -0.0 だった
