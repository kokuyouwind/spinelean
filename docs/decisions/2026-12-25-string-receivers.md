# 受け手のクラスが文面からわからない String のメソッド（2026-12-25）

## 決めたこと

`x.to_s << "px"` や `t = s[0, 2]; t.upcase!` のように、新しい String を返すメソッドの受け手のクラスが文面からわからない形は、
その String に同一性がなく、書き換えたところで対象外になっていた。値が書き換えられうるか、同一性か凍結が見えうるとき
（[2026-12-25-string-identity.md](2026-12-25-string-identity.md) の `harness/string_flow.rb` が判断する）だけ、**動くときに受け手の
クラスを見て**、新しい String にするかを決める。

| 書き方 | 新しい String にするとき | そのままにするとき |
| --- | --- | --- |
| `x.to_s` | x が Integer・Float・Array・Hash・Rational・Complex | String（自分を返す）、nil・true・false（凍結した String） |
| `x.inspect` | 上のクラスと String・Symbol・nil | ほか |
| `x[i]`・`x.slice(…)`・`x.delete(…)`・`x.reverse` | x が String（`[]` は MatchData も）で、結果が String | Array・Hash（しまってある String そのものを返す） |
| `m.named_captures`・`m.deconstruct_keys(…)` | m が MatchData。値の String をそれぞれ新しくする | ほか |

そのほかに、次も読む。

- `x.to_s * n` と `x.to_s + y`
- `+x` で、x の出どころが全部リテラルのとき。まだ書き換えていないリテラルの `+x` は、CRuby でも Spinel でも新しい String になる
- 既定の引数、配列を分けて代入した値、`*xs` で渡した値を通る流れ
- `-"lit"` と、`"lit".freeze` を書き換えて例外を受け止めるファイル（`frozen?`・FrozenError と書いていないもの）

## CRuby と Spinel で違うもの

`Symbol#to_s` は、CRuby では新しい String、Spinel では凍結した String を返す。リテラルと同じ `%str_lit`
（[2026-12-25-string-literals.md](2026-12-25-string-literals.md)）に読む。

`"abc".frozen?` は、印のないファイルでは CRuby が false、Spinel が true になる。これまで `LiteralValuePass` が両方で false に書き換えて
いて、**Spinel モードの答えが違っていた**。書き換えをやめて、`%str_lit` に読む。`+x` のあるファイルでも、じかに調べるリテラルは読む。

## Lazy

代わりのクラス `Lazy__sr` に `size` と `zip`（配列だけ、ブロックなし）を足し、`chunk_while { … }.to_a` を読む。大きさは、`map`・
`with_index`・`zip` は元のまま、`take`・`drop` は計算し、`select` などは nil。`size` と書かないファイルの読み方は変えない。

## 読まないもの

- ブロックの引数 `x` の `x[0]` と、`x[i] << v` の `x[i]`。ほとんどが配列で、包むと証明の対象の読み方が長くなるだけなので、
  String だったときは対象外で止める
- `+x` の x の出どころに、リテラルでないものが混ざるとき

包み忘れは対象外で止まるだけだが、既にある String を包むと誤った値になる。迷う形は包まない。

## 確かめ方

- `harness/string_identity_check.rb` に、受け手のクラスがわからない形を 14 種類足した。CRuby・Spinel の両方と比べる
- `harness/small_forms_check.rb` に、lazy の `size` と `zip` を足した
- `tests/programs/with_unit.rb`: 数を渡すと新しい String、String を渡すと渡した String 自身が変わることを証明した

Spinel のテストと `tests/programs` の 18,164 本のうち、読み方が変わったのは 380 本。新しく 29 本が CRuby と一致し、一致しなくなったものと、
新しく違う出力になったものはない（CRuby モード）。変わった Spinel のテストは、Spinel モードでも期待する出力と比べた。
