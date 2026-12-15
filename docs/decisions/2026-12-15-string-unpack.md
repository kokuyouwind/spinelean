# String#unpack・unpack1 と Symbol#encoding（2026-12-15）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」、
2026-12-14「4並列で動かし続けて」）の並行の作業。docs/coverage/features.md の String・Symbol の「未」「一部」の項目から選んだ。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `s.unpack(fmt)` | 書式どおりに取り出した値の配列 | pack.c の `pack_unpack_internal`（`UNPACK_ARRAY`） |
| `s.unpack1(fmt)` | 最初に取り出した値（なければ nil）。後ろの書式は読まないので、後ろの誤りは例外にならない | `UNPACK_1` |
| ブロックつきの `s.unpack(fmt) { \|v\| }` | 値を順に渡して nil | `UNPACK_BLOCK` |
| `Symbol#encoding` | 名前が ASCII だけなら `#<Encoding:US-ASCII>`、ほかは `#<Encoding:UTF-8>` | `sym_encoding` |
| Encoding の `name`・`to_s`・`inspect`・`==`・`eql?`・`ascii_compatible?`・`dummy?` | | encoding.c |

書式は、整数（`c C s S i I l L q Q j J n N v V`。修飾子 `_ ! < >`）、文字列（`a A Z`）、ビットと16進（`b B h H`）、`U`（UTF-8）、
`w`（BER）、`m`（base64。`m0` は厳密）、`M`（quoted-printable）、`u`（uuencode）、位置（`x X @`）と、数・`*`・空白・`#` の注釈、
`%` と知らない型の ArgumentError、修飾子の誤りと `pack length too big` の例外。x86_64 の Linux の大きさ（long は 8 バイト、
リトルエンディアン）を使う。数が足りない整数の書式は CRuby と同じく末尾に nil を置く（`unpack1` とブロックには渡さない）。

## 意味論に入れる場所

- 書式の読み取りは新しいファイル `lean/SpinelSem/UnpackOps.lean`（`unpackRun`）。意味論の文字列の UTF-8 のバイト
  （`strBytes`）を読み、取り出した値（整数・バイトの並び・末尾の nil）と、途中で起きた例外を返す
- 評価器は `strAllocO` の `unpack`（`strArrNames` に足した）、`strMiscSend` の `unpack1`（`strMiscNames`）、
  `strValBlockO` のブロックつきの `unpack`（`strItemsO` で値を渡して nil）。`builtinMethodNames` の String に `unpack`・`unpack1`
- 取り出した String は ASCII-8BIT（`a A Z m M u`）か US-ASCII（`b B h H`）だが、意味論の `.str` にする。印字できる ASCII と
  名前のある制御文字（`\a \b \t \n \v \f \r \e`）だけの中身の ASCII-8BIT の String は、`encoding` のほかは UTF-8 の String と
  同じに振る舞う（2026-12-15 に CRuby 4.0.4 で、連結・`ljust`・`tr`・`sub`・`<<`・`==`・Hash のキー・`to_sym` など 50 余りの
  操作で確かめた）。名前のない制御文字は `inspect` が違う（ASCII-8BIT は `"\x00"`、UTF-8 は `"\u0000"`。差分テストで見つけた）
- Encoding のオブジェクトは Regexp と同じ値オブジェクト `.obj "Encoding" [("@name", 名前)]`（`encodingVal`）。メソッドは
  `encodingMethods`（本体は `"".%rx(…)` から `encSend`）、`inspect` は `reObjInspect?`
- `harness/ast.rb` の `SENDS` に `unpack`・`unpack1`・`encoding`・`ascii_compatible?`・`dummy?`、`STRING_BLOCK_SENDS` と
  `BLOCK_SENDS_WITH_ARGS` に `unpack`、String の `OPEN_CLASSES` に `unpack`・`unpack1`

## 意味論の対象外にしたもの

- 浮動小数点数の書式（`e E f F d D g G`）とポインタの書式（`p P`）
- ASCII でないバイトか名前のない制御文字を含む String を取り出すもの（`"\0".unpack("a")` など。上の `inspect` の違い）
- 2**63 以上の整数を取り出すもの（`Q`・`J`・`L_`・`w` の大きな値。Spinel モードの int64 に収まらない）
- 数が足りない分の nil が 100000 個を越えるもの（CRuby は大きな配列を作る）
- 例外になる書式のブロックつきの `unpack`（CRuby は前の値をブロックに渡してから例外にする）と、書き換えできる String の
  ブロックつきの `unpack`（CRuby はブロックが受け手を書き換えても元の場所を読み続ける）
- `offset:` のキーワード引数、書式でない引数（TypeError）、印字できない文字を含む書式の知らない型の例外（CRuby はメッセージの書式を
  inspect する）
- `String#encoding`・`String#b`・`force_encoding`: 意味論の文字列は符号化を持たない。`1.to_s.encoding` は US-ASCII、
  `"1".encoding` は UTF-8 のように、同じ中身でも作り方で違うので、値から決められない

## 入れなかったもの（String の残り）

- 書き換えできる String（`+"..."`）のブロックつきの `gsub`・`sub`・`scan`・`split` と、ブロックつきの `gsub!`・`sub!`:
  CRuby はブロックの後に受け手の中身の場所と長さが変わったかを調べ（`str_mod_check`）、変わっていれば RuntimeError にする。
  中身を書き換えて同じ中身に戻すと、場所が変わったかは CRuby の中の置き方（埋め込みか、共有か）で決まり、意味論の値から決められない。
  docs/decisions/2026-12-12-string-blocks.md と同じ判断（書き換えのない String のブロックつきのものは対応済み）
- `to_r`・`to_c`（Rational・Complex の値がない）、`crypt`（libc の DES）

## Spinel との差

harness/unpack_check.rb（固定シード 1 の 400 件）と tests/programs/string_unpack_spinel_bugs.rb。下書きは非公開 Artifact の
reports/2026-12-15-unpack-format-checks.md。

- `unpack1` が書式の後ろまで読み、後ろの誤りを例外にする（CRuby は最初の値で返る）
- 厳密な base64 の `m0` が、`=` で埋めていない入力を例外にせず読む
- 修飾子の誤り（`C_`・`s<>`）を例外にしない
- ブロックつきの `unpack` を `break` で抜けた値が nil
- 数が足りない整数の書式の nil を、ブロックに渡し、`unpack1` の値にする（CRuby は配列の末尾に置くだけ）
- 数のない `@`（`"@ H*"`）を `@1` と読み、`@*`（残りの長さの位置）を末尾と読み、数の 0（`s0`）の後ろの書式を読み違える
- base64 の `m` の `=` の後ろと quoted-printable の `M` の読み方（差分テストでは比べていない）
- 大きな数（`C99999999999999999999`）でメモリを使い切って落ちる（CRuby は RangeError。テストには入れていない）

凍結した定理の主張は変えていない。
