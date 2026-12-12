# Integer の配列を返すメソッドと gcd・lcm（2026-12-13）

docs/decisions/2026-12-13-int-more.md で残した、結果が配列になる Integer のメソッド（`digits`・`divmod`・`coerce`・`gcdlcm`）と
`gcd`・`lcm` を足す。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足し方: 本体を意味論の式で書いて組み込みのメソッドの表に置く

配列はヒープに置くので、`evalSend` のような値だけの関数では返せない。`dispatchO` に Integer の場合を足すと、
`dispatchO_int`・`dispatchO_int_open` の前提が変わる。代わりに、本体を意味論の式（`Expr`）で書いたメソッド `intArrMethods` を
組み込みのメソッドの表（`builtinEnumTable`。Enumerable の本体や `Kernel#loop` と同じ表）に置いた。名前は `builtinMethodNames` に
入れないので、`12.gcd(18)` は開いたクラスに足したメソッドと同じ道（`primSendO` の `inv`）を通り、`invokeO` がプログラムのメソッド表、
なければこの表の順に探す。新しい評価の規則は要らず、`dispatchO` は変えていない。

### gcd・lcm と、Integer を開いて定義し直すプログラム

tests/programs/int_gcd_open.rb は Spinel の builtins/integer.rb のとおりに `class Integer` で `gcd`・`lcm`・`gcdlcm` を定義する。
CRuby では組み込みのメソッドを定義し直すと、定義したほうが呼ばれる。上の足し方では `invokeO` がプログラムのメソッド表を先に探すので、
意味論も同じになる。名前を `builtinMethodNames`（定義させない名前）に入れる案は、このプログラムが書けなくなるので採らなかった。

- `gcd` の本体は Spinel の `Integer#gcd` と同じ式にした（int_gcd_open.rb を読んだ形と一致する。`Specs/IntArrays.lean` の
  `intGcdE_eq` が `rfl` で示す）。証明済みの `gcd_body` をそのまま使える
- `lcm`・`gcdlcm` の中の最大公約数は `%gcd`・`%lcm`（Ruby では定義できない名前）を呼ぶ。プログラムが `gcd` だけを定義し直しても、
  組み込みの `lcm` はそれを使わない（CRuby の `rb_lcm` も組み込みの `rb_gcd` を呼ぶ）

## 値（CRuby 4.0.4 の numeric.c・bignum.c・rational.c）

| メソッド | 値 |
| --- | --- |
| `digits(base = 10)` | 下の桁からの配列。0 は `[0]`。負の受け手は Math::DomainError（base より先に調べる）、負の base は「negative radix」、2 未満の base は「invalid radix」の ArgumentError |
| `divmod(w)` | `[商, 余り]`。Integer の w は `[div, modulo]`。Float の w は CRuby の `flodivmod`（`floDivmodQ`）の商と `modulo`。商が NaN・無限大なら FloatDomainError |
| `coerce(w)` | Integer は `[w, self]`、Float は `[w, self.to_f]`、nil・true・false は TypeError |
| `gcd`・`lcm`・`gcdlcm` | 最大公約数・最小公倍数（どちらも 0 以上）・その組。Integer でない引数は TypeError「not an integer」 |

- `divmod` の Float の商は `div` と違うことがある（`1.divmod(0.1)` は `[9, 0.09999999999999995]` だが `1.div(0.1)` は 10。
  `(-7).divmod(Float::INFINITY)` は `[-1, Infinity]` だが `(-7).div(Float::INFINITY)` は 0）。商は内部の `%divmod_q`（`intDivmodQE`）が計算する
- 意味論の対象外: Integer でない `digits` の base（CRuby は Float を切り捨てて使う）、String などの `coerce` の引数（CRuby は `Float(w)` で読む）
- `Math::DomainError` を例外クラス（`excParent`、ast.rb の `EXC_CLASSES`）に足した。上は StandardError
- Spinel モード: 途中と結果が int64 に収まらなければ RangeError（`Integer::MIN.gcd(6)` は `-self`、`MAX.lcm(MAX - 1)` は `*`、
  `MIN.divmod(-1)` は `/`、Float の商は「float out of Integer range」）。固定版の Spinel も同じく RangeError で止まる

## Spinel との差

tests/programs/int_arrays.rb は CRuby・Spinel・意味論で一致する。ランダムな差分テスト（harness/int_arrays_check.rb）で2つ見つけた。
下書きは非公開の Artifact「Spinel バグ報告の下書き」に足した。

- `Integer#divmod` に NaN を渡すと、Spinel は FloatDomainError でなく RangeError（`Float#divmod`・`Integer#div` は FloatDomainError）。
  差分テストでは NaN・無限大を Integer にする呼び出しを Spinel と比べるプログラムから外した
- `(-5).digits(1)` は CRuby では Math::DomainError（受け手を先に調べる）だが、Spinel は ArgumentError「invalid radix 1」

凍結した定理の主張は変えていない。
