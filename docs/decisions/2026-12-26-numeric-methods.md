# 数のメソッドに、Integer でない数や境目の値を渡す（2026-12-26）

## 困りごと

Integer・Float・Rational・Complex のメソッドで「意味論の対象外」になって止まる Spinel のテストが 273 本あった。多くは、個数・位置・桁数に
Float や Rational を渡す呼び出し、答えが Rational や Complex になる累乗、整数の端（`2**63` など）を渡す呼び出しだった。
調べる途中で、止まらずに違う値を返す形も見つかった（下の「直した誤り」）。

## 決めたこと

- **個数・位置・桁数に渡す数**: CRuby の `NUM2LONG` と同じに読む（`numToLongE`）。Float と Rational は0の側に切り捨て、虚部が正確な 0 の
  Complex は実部を使い、収まらなければ RangeError になる（NaN も「float NaN out of range of integer」の RangeError）。整数部分が 64 ビットに
  収まらない Rational と、実部がそういう Rational の Complex は対象外、実部が NaN の Complex は FloatDomainError。Array の `first`・`take`・`rotate`・`fetch`・`fill` など、String の
  `*`・`ljust`・`byteslice` など、Integer の `digits`・`to_s`・`[]`、Range の `first`・`last` に使う
  - `each_slice(2.5)`・`each_cons(2.5)` は、ブロックがあるときだけ読む。ブロックがなければ Enumerator が渡された 2.5 を覚え、`inspect` で見えるので、対象外のまま
- **累乗と変換**: `Integer ** Rational`・負の Float の分数乗、`fdiv`・`coerce`・`Integer()`・`Float()`・`rationalize` の答えと例外を、
  受け手と引数の組ごとに CRuby に合わせる。Spinel モードの負の Float の分数乗は、Spinel が三角関数を別の式で計算するので対象外のまま
- **15 桁からの `round`・`floor`・`ceil`**: CRuby モードは有理数で丸める CRuby の手順を写す。Spinel モードは、Spinel と同じく、値を10進で正確に書いて
  桁を丸め、最も近い倍精度に直す（`floatRoundSpinel`）。NaN と無限大は、CRuby では値のまま、Spinel の `floor(15)` では FloatDomainError になる
- **`int` に収まらない桁数の `Float#round`・`floor`・`ceil`・`truncate`**: CRuby は RangeError にする。Spinel は、桁数がリテラルか計算した値かで
  結果が変わる（`x.floor(2147483648)` は 0.0、`x.floor(2**31)` は RangeError）。値からは見分けられないので、Spinel モードでは対象外のまま
- **`step`・`upto`・Range**: 幅や終わりが Rational の `step`・`upto`・`downto`、Rational・Complex・文字列を渡す `cover?`・`===`・`overlap?`・`min`・`max` を読む
- **`sum`**: 途中で Integer・Rational・Float が混ざるときの、誤差の補い方の始まる位置を CRuby に合わせる
- **並べ替えのブロック**: `sort { Rational(a - b, 2) }` のように、数を返すブロックを読む

## 直した誤り

意味論が対象外にせず、CRuby と違う結果にしていた形。

- 15 桁以上の `Float#floor(n)`・`ceil(n)` の最後の桁
- 端が Integer でない Range の `max(n)` が、n の変換と負の検査より先に「can't iterate from Float」を起こしていた
- Bignum（2^62 以上など）の `n[b, l]` と `n[b..e]` は、`b`・`l`・`b + l` が 64 ビットに収まらなければ RangeError（`long long`）。前は 0 を返していた
- 読む前の書き換え（`round(n, half: …)` など）が、15 桁以上で、ちょうど半分の値を間違った側に丸めていた。10 万件の半分の値で CRuby と比べて、違いは 0 件
- `bin/spinelean check` の止まった行を探す仕組み（`harness/locate.rb`）は、`sort` のブロックが呼ぶメソッドにも出力の印を入れていて、印のせいで
  並べ替えが対象外になっていた。`<=>` が呼ぶメソッドと同じく、印を入れないようにした

## 考えた別の案

- 引数を読む前に `Integer(x)` に書き換える: 引数を先に確かめる順と、例外の文面が変わる。`nil` や `"2"` で違う例外になるので、意味論の中で変換した
- Spinel モードの 15 桁からの丸めを対象外のままにする: 境目の値の食い違いこそ証明で確かめたい、というユーザーの方針に合わない。Spinel の計算は10進の
  正確な丸めなので、そのまま書けた

## 気づいたこと

CRuby 4.0.4 で `(2**62)[2**63 - 1, 2]` のような、位置や幅が 2^63 に近い呼び出しを1つのプロセスで続けて試すと、GC の途中で落ちることが
あった（別々のプロセスで1つずつ動かすと、どれも落ちない）。原因の呼び出しは絞っていない。
意味論は 2^30 を超える左へのずらしを対象外にし、右へのずらしは数学どおりの値（0 か −1）にしている。

## 残り

- Spinel モードの、大きい整数を部分に持つ Rational・Complex（11 本）。Spinel は Complex の部分を倍精度で持つので、丸めの写しが要る
- `while` の中で 64 ビットを越える変数（8 本）、名前が実行時に決まる `send`（6 本）、Spinel モードの負の Float の分数乗（6 本）、`String#to_c`（4 本）
- 指数が Complex の累乗（`2 ** Complex(1, 2)`）、Rational と Float が混ざる配列の `sort`（CRuby モード）
- `Complex#rationalize`、`Integer#round(Complex)`、`Range#cover?(Complex)`、`5.to_r { }`、ブロックなしの `each_slice(2.5)`
- 書き換えで読めそうな形（約 10 本）: 数でない値を渡す `rand`、文字列からの `Complex()`、数の代わりに Time を渡す呼び出し
