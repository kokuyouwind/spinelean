# 書き換えが静かに違う結果を出していた形を直す（2026-12-25）

main の全部の検査（`splat_check.rb`・`rewrite_mix_check.rb` の種 122516）で見つかった2つと、同じ原因を探して見つけた1つを直す。

## format・sprintf の1つ目が String でない

`ValueOpPass` は `format(f, x)` を `f % x` に写していた。`f` が nil や Integer だと、CRuby は `format` の TypeError
（`no implicit conversion of nil into String`）なのに、`nil % x` の NoMethodError や `3 % x` の余りになっていた。

String でないときは、組み込みの値なら CRuby と同じ TypeError にする。自作のクラスのオブジェクトは `to_str` を持ちうるので、
意味論の対象外で止める。`f % x` のほうは、もともと `f` のメソッドなので変えない。

## `$~` を置く呼び出しを、補いの関数の中で動かしていた

`$~`・`$1` はメソッドの呼び出しごとにある。書き換えが `s[k]` を `__sr_at(s, k)` のような関数に移すと、`k` が正規表現のとき、
`$~` は補いの関数の側に置かれ、呼んだ側の `$1` は前の値のまま残る。次の2つがそうだった。

- `DefaultProcPass`（`default_proc=` のあるファイル）の `h[k]` と `h[k] ||= v` など
- `MethodPass`（Method の `owner` や `unbind` などを使うファイル）の `x[k]`・`x[k, n]`・`k === x`

`$~` を読む書き方があるファイルで、鍵が正規表現かもしれないとき（`sets_last_match?`）は、関数を呼ばずに、
値の種類の場合分けをその場に展開する。後の `LastMatchPass` は、その場の `s[k]` を今までどおり扱う。
ほかのファイルの書き換えは変わらない。

`$~` を読まないファイルでも展開する案は、既にある仕様の生成物が変わるので採らない。

### ほかの書き換えの調べ方

`tests/programs` のプログラムの後ろに、`$~` を置くメソッド 20 種類（`[]`・`slice`・`sub`・`gsub`・`match`・`=~`・`===`・`scan`・
`index`・`partition`・`start_with?`・`case` など）を呼んで `$1` を表示する文を足し、書き換えの前後を CRuby で動かして比べた。
前に置いたプログラムによって、働く書き換えの段が変わる。`$1` が違う値になったのは上の `MethodPass` だけだった。

クラスの名前を変える書き換え（`singleton_objects.rb` など5本）は、`x.inspect` の後ろに `.gsub("Clock__sr_1", "Clock")` を足すので、
書き換えた文面を CRuby で動かすと `$~` が変わる。意味論はこの形を対象外で止めるか、CRuby と一致し、違う値にはならない（100 通りで確かめた）。
