# Integer の問い合わせと割り算の仲間（2026-12-11）

対応状況の一覧（docs/coverage/features.md）で、Integer のメソッドは 92 のうち 24 しか意味論が CRuby と同じ結果を出していなかった。
ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）に従い、
Spinel が CRuby と同じ結果を出し、意味論の根っこ（評価器の制御・ヒープ）を触らずに済む Integer のメソッドを1つのまとまりで足す。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `positive?`・`negative?` | `0 < n`・`n < 0` | `int_pos_p`・`int_neg_p` |
| `nonzero?` | 0 なら nil、ほかは n | `num_nonzero_p` |
| `integer?`・`finite?`・`infinite?` | true・true・nil | `int_int_p`・`num_finite_p`・`num_infinite_p` |
| `succ`・`pred` | `n + 1`・`n - 1` | `rb_int_succ`・`rb_int_pred` |
| `div(b)` | 床除算（`/` と同じ） | `rb_int_idiv` |
| `modulo(w)` | `n % w` と同じ（Float の引数も） | `rb_int_modulo`（`%` と同じ関数） |
| `remainder(b)` | 0 の方へ切り捨てる割り算の余り（`Int.tmod`） | `int_remainder` |
| `ceildiv(b)` | 天井除算（`-((-n).fdiv b)`） | numeric.rb の `-div(0 - other)` |

- 0 で割ると ZeroDivisionError（`divided by 0`）
- `div`・`remainder`・`ceildiv` の引数が Float のものは意味論の対象外（CRuby は `div` で Integer、`remainder` で Float を返す。
  まだ確かめていない）。数でない値は `/` と同じ TypeError
- Spinel モード: 結果が int64 に収まらなければ RangeError（`succ` は `+`、`pred` は `-`、`div`・`ceildiv` は `/` の名前で）。
  途中の値は見ない

## 意味論に入れる場所

`evalSend` の場合の並びに足すと既存の証明の展開が重くなるので、`evalSendMore` に「Integer の値は `intSendMore`」の場合を1つ足し、
`intSendMore` に場合を並べた（最後は今までどおり `evalUnary`）。`builtinMethodNames` の Integer に名前を足したので、
組み込みのクラスを開いてこの名前のメソッドを定義し直すことはできない（`gcd`・`lcm` は tests/programs/int_gcd_open.rb が
開いて定義しているので、今回は足さない）。

`harness/ast.rb` の `SENDS` と `OPEN_CLASSES` に同じ名前を足した（`SENDS` には `pred` も。`succ` はすでにあった）。

## Spinel との差

`ceildiv` は Spinel では途中の値で RangeError になることがある: `(-2**63).ceildiv(1)` は CRuby では `-2**63`、
Spinel では `integer overflow in /`。`5.ceildiv(-2**63)` は CRuby では 0、Spinel では `integer overflow in -@`。
CRuby の定義どおり `-div(0 - other)` を int64 で計算しているため。結果は int64 に収まるので意味論は CRuby と同じ値を返し、
Spinel の誤りとして下書きにした（非公開 Artifact「Spinel バグ報告の下書き」の reports/2026-12-11-ceildiv-intermediate-overflow.md）。

凍結した定理の主張は変えていない。
