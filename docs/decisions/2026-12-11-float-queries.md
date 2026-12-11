# Float の問い合わせと割り算の仲間（2026-12-11）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の3本目。
Integer の問い合わせと割り算の仲間（docs/decisions/2026-12-11-int-queries.md）と同じ並びの Float のメソッドのうち、Spinel が
対応していて CRuby と同じ結果を返すものを1つのまとまりで足す。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `abs`・`magnitude` | 符号を正にした値（`-0.0.abs` は `0.0`、NaN は NaN） | `flo_abs` |
| `zero?`・`positive?`・`negative?` | `x == 0.0`・`x > 0.0`・`x < 0.0`（NaN と `-0.0` はどれでもない・`zero?` だけ真） | `flo_zero_p` ほか |
| `nonzero?` | 0 なら nil、そうでなければ自分（NaN は自分） | `num_nonzero_p` |
| `integer?` | 常に false | `num_int_p` |
| `finite?`・`infinite?`・`nan?` | 無限大でも NaN でもないか・無限大なら符号の 1 か -1（ほかは nil）・NaN か | `flo_is_finite_p` ほか |
| `abs2` | `x * x` | `num_abs2` |
| `to_int` | `to_i` と同じ | `flo_to_i` |
| `next_float`・`prev_float` | 正・負の無限大の方向の隣の倍精度（C の `nextafter`） | `flo_next_float` ほか |
| `fdiv(y)`・`quo(y)` | `x / y` | `flo_quo` |
| `modulo(y)` | `x % y` | `flo_mod` |
| `div(y)` | y が 0（`0`・`0.0`・`-0.0`）なら ZeroDivisionError、そうでなければ `(x / y).floor` | `num_div` |
| `remainder(y)` | 下の「Spinel との差」 | `num_remainder` |

- 引数 y は Float か Integer。数でない値は `/`・`%` と同じ TypeError
- `to_int`・`div` の NaN・無限大は FloatDomainError。Spinel モードで結果が int64 に収まらなければ RangeError（`floor` と同じ `floatToInt`）
- `next_float`・`prev_float` は新しいファイル `FloatQueryOps.lean` に、ビット列に 1 を足す・引く形で定めた
  （`floatNextUp`・`floatNextDown`。IEEE 754 binary64 のビット列は符号を除けば値の順に並んでいる）
- `divmod` は配列を作る（ヒープに置く）ので、このまとまりには入れない。`between?`・`clamp`・`eql?` も入れない（Comparable の仲間として別に足す）

## 意味論に入れる場所

`Eval.lean` に `floatSendMore`（Float の値の、`evalSend` の場合の並びにないメソッド）を足し、`evalSendMore` の Float の場合から呼ぶ。
`intSendMore` と同じ形で、`evalSend` の場合の並びには足していない。`builtinMethodNames` の Float に同じ名前を足したので、
組み込みのクラスを開いてこの名前のメソッドを定義し直すことはできない（tests/programs で定義し直しているものはない）。
`harness/ast.rb` の `SENDS` と `OPEN_CLASSES` に同じ名前を足した（`abs`・`zero?`・`div` などは Integer の分で `SENDS` にもとからある）。

## Spinel との差

`Float#remainder` は CRuby と Spinel で計算のしかたが違う。

- CRuby は Numeric の `num_remainder`: `z = x % y` を作り、z が 0 でなく x と y の符号が逆なら `z - y` を返す（y が無限大の Float なら x）。
  `z - y` は倍精度で丸めるので、y が x よりずっと大きいと答えが崩れる（`(-4.5).remainder(4.0e25)` が `0.0`、
  `(-4.05279373087214e+23).remainder(4.4366733805453885e+26)` が `-4.052793730872277e+23`）。積がアンダーフローする場合の
  `%` の符号の合わせ方（docs/decisions/2026-11-30-float-mod-round.md）も引き継ぐ
- Spinel は C の `fmod(x, y)`（`sp_fremainder`。y が 0 なら ZeroDivisionError）。上の例は `-4.5`・`-4.05279373087214e+23` で、
  ドキュメントの `x - y * (x / y).truncate` を正確に計算した値になる

意味論はモードごとにそれぞれを写した（`floatRemainderE`）。差は CRuby 固有の挙動に近いが、Spinel が CRuby と違う値を返すので、
非公開 Artifact「Spinel バグ報告の下書き」に仕様差として下書きした（reports/2026-12-11-float-remainder-fmod.md）。

ほかに試した範囲（abs から quo まで、0.0・-0.0・無限大・NaN・非正規化数・最大の値と、ランダムなビット列の倍精度）では、
Spinel は CRuby と同じ値と例外を返した（harness/float_query_check.rb。`modulo` のアンダーフローの差は `%` と同じで既知）。

凍結した定理の主張は変えていない。
