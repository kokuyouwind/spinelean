# int64 の外の整数リテラルと `rescue`、MatchData の添字、`default_proc=`（2026-12-24）

[意味論の対象外で止まる形を減らす](2026-12-24-out-of-model.md)と[その2回目](2026-12-24-heap-objects.md)の続き。`Eval.lean` を変えないと
決まらない形のうち、値を CRuby と Spinel の両方と合わせられるものを足した。基準は CRuby 4.0.4。

## int64 の外の整数リテラルと `rescue`

Spinel は、整数があふれたときに RangeError を出すか、値を Bignum で持つかを型の推論で決める。意味論の Spinel モードは、あふれを
RangeError にする。そのため、int64 の外のリテラルと `rescue`・`ensure` の両方があるプログラムは、`RunResult.adjust` が結果ごと対象外にしていた。

いまは、対象外にするのを、int64 の外のリテラルと **`ensure`** の両方があるプログラムだけにした。

- `rescue` があふれの RangeError を捕まえると、その場で対象外になる（`rescueO` の `spinelOverflowRescue`）。`adjust` で重ねて止める必要がなかった
- 捕まえなかった RangeError は最後まで伝わるので、`spinelPromotion` が対象外にする
- `ensure` は、どんな例外でも途中で本体を動かし、別の例外や出力に変えうる。ここだけは文面から決める

[1回目の記録](2026-12-24-out-of-model.md)には「定理の前提を足さないと証明が通らない」と書いた。それは、多倍長と固定長の2つの結果を比べる試作の話で、
この形では `runProgram` の作りが変わらない。どの定理の主張もそのまま証明できた。

### 選ばなかったやり方

- 多倍長で動かした結果と固定長で動かした結果を比べ、同じなら値にする。`ensure` のあるプログラムも救えるが、`program_output_of_top` の前提を足す必要がある
- `adjust` の条件をなくす。`ensure` の中の出力が、Spinel と違っても見つからない

## MatchData

`m[1..]`・`m[1, 2]`・`m[1.9]`・`m["名前"]`、引数がいくつでもよい `values_at`、`deconstruct_keys` を値にした。変換できない引数は TypeError、
知らない名前は IndexError。Spinel が CRuby と違う形は対象外のまま（C の `int` に収まらない番号、`m[0, nil]`、型の違う引数が nil・true・false のとき、
Float の端の Range が範囲の外のとき）。

## `Hash#default_proc=`

`Hash.new { |h, k| … }` と同じ書き換え（`DefaultProcPass`）で読む。Proc を入れた目印のオブジェクトを既定値にし、`h[k]`・`h.default`・
`h.default_proc` が目印の中身を見る。Proc でないものと、引数を2つ受け取れない lambda は、もとの `default_proc=` に任せる。
`&.` や `send` で呼ぶプログラムと、`default` などを自分で定義するプログラムは書き換えない。

`default_proc=` のある文面は、そのままで読めても書き換える（書き換えないと、動かしたところで対象外になる）。

## そのほか

- `n.chr` の範囲の外のメッセージ: 64 ビットに収まらない n では「bignum out of char range」
- 添字に Rational を渡す形: Float と同じく 0 の方向に切り捨てる

## 直していない誤り: int64 に収まらない添字

`[1, 2, 3][2**70]` と `"abc"[2**70]` は、CRuby と Spinel では RangeError（`bignum too big to convert into 'long'`）だが、意味論では nil になる。
前からあった誤りで、大きいリテラルと `rescue` のあるプログラムが動くようになって見つかった。

評価器の側は短い変更で直せる。ただし、`evalSend_index` など「どんな整数 i でも `xs[i]` は `arrIndex xs i`」と書いた補題に「i が int64 に収まる」という
前提を足す必要がある。`arrIndex` を使うファイルは 144 ある。主張を弱める変更になるので、ここでは直さず、
[信頼する基盤の一覧](../trust-boundary.md)の「わかっている意味論の誤り」に条件を書いた。Spinel のテストで食い違うのは
`boxed_bignum_index.rb` の1本。

## 件数

1回目の後に残っていた 1,944 本を、2回目の変更の上で数えた。

| 形 | 対象外から一致になった本数 |
| --- | --: |
| `Eval.lean` の変更（大きい整数と `rescue`・MatchData・`chr`・Rational の添字） | 41 |
| `default_proc=` | 10 |

大きい整数のリテラルと `rescue` の両方が理由だった 93 本のうち、一致したのは 24 本。残りは、あふれを捕まえる・`ensure` がある・ほかの理由でも止まる。
ほかの変更（`Enumerable` の each の値の修正など）も入った木で、この変更の前後を数え直すと、一致になったのは 52 本。新しい不一致は上の `boxed_bignum_index.rb` の1本で、前は対象外に隠れていた。前に一致していた 5,096 本は、どれも前と同じ結果のまま。

## 確かめ方

- `tests/programs/big_integer_rescue.rb`・`matchdata_groups.rb`・`hash_default_proc.rb`・`share_big.rb`: CRuby・Spinel・意味論で一致。
  `hash_default_proc_spinel_bug.rb` は Spinel だけが違う
- `harness/helper_check.rb`: `default_proc=`・`default`・`default_proc` を混ぜたランダムなプログラムの、書き換えの前後を CRuby で比べる
- `harness/source_rewrite_check.rb` を引数なしで流し、書き換えの前後を全部比べた
