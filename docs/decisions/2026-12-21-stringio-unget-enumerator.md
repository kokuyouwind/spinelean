# StringIO の ungetc・ungetbyte・binmode と、ブロックなしの each_*（2026-12-21）

ユーザーの方針（対応範囲を広げるスレッドは、`docs/coverage/features.md` の「未」「一部」から選ぶ。2026-12-11）と、「実装範囲はおすすめで進めてよい」
（2026-12-02）に沿って、StringIO の残りを広げた。基準は CRuby 4.0.4（stringio 3.2.0 の ext/stringio/stringio.c）と Spinel 3e1072e301。
Value・HeapObj・Expr に構成子は足していない。評価の規則（`eval`）も変えていない。変えたのは StringIO の表（`sioMethods`）と、Enumerator の
`%next_ok`・`rewind`・`enumrKinds`、StringIO の上の Enumerator を見分ける内部メソッド（`%lazy_sio` を `%sio_src` に広げた）。

## 調べたこと

前の決定（docs/decisions/2026-12-17-stringio.md）では、ブロックなしの `each_char`・`each_byte`・`each_line` は Spinel が LocalJumpError、
`ungetc`・`ungetbyte` は NoMethodError だったので対象外にした。固定を上げた Spinel 3e1072e301 では、どれも CRuby と同じに動く
（Enumerator の `next` が Fiber で読みかけの位置から続けるところも、`binmode` のあとの `string=` が ASCII-8BIT のまま読むところも同じ）。
ただし `StringIO.new("lit")`（リテラル）への `ungetc` は、CRuby 4.0 では chilled で書けるが Spinel は凍結していて IOError（前の決定の書き込みと同じ）。

## 決めたこと

### `ungetc(c)`・`ungetbyte(c)`（`strio_ungetc`・`strio_ungetbyte`・`strio_unget_bytes`）

- 閉じていれば IOError（意味論の対象外）、中身が書き換えのない値（リテラル）なら意味論の対象外。`replace` に自分を渡して確かめる。
  nil と空の String は何もしない。値はいつも nil
- 押し戻すバイト列が位置より短ければ、位置の前を上書きして位置を下げる（位置が終わりより後なら間を `"\0"` で埋める。書き込みの `sioWriteSE` に
  書かせる）。長ければ、位置から後ろの前に置いて位置を 0 にする（位置より前は消える。CRuby の `memmove` と同じ）
- String はバイトのまま押し戻す（`ungetc` は中身と違うエンコーディングなら変換を試みるが、正しい UTF-8 どうしでは変わらず、変換できない
  ASCII-8BIT もバイトのまま押し戻す）。書き込みと同じく、押し戻すものが正しい UTF-8 で、押し戻した前と後ろが文字の境目のときだけ
  （ほかは中身が壊れた UTF-8 になるので意味論の対象外）。中身の String そのものを渡しても、先に複製するので CRuby と同じ（確かめた）
- `ungetc` の Integer は ASCII の文字（0〜127）だけ。ほかの文字を UTF-8 のバイトにする式が意味論にない（`Integer#chr(enc)`・`String#<<` の
  ASCII でない Integer は対象外）ので対象外。0x110000 から int の終わりまでは CRuby も Spinel も RangeError（`N out of char range`）。
  サロゲート・負の数は CRuby が壊れた UTF-8 のバイトを押し戻し、Spinel は RangeError、int の外はメッセージが違うので対象外。
  `Integer#chr` は US-ASCII の String（名前のない制御文字の `inspect` が違う）なので、ASCII の文字を並べた String から切り出す（`sioAsciiE`）
- `ungetbyte` の Integer は下位 8 ビット（`% 256`）で、ASCII の範囲だけ

### ブロックなしの `each_byte`・`each_char`・`each_codepoint`・`each_line`・`each`

`RETURN_ENUMERATOR` と同じく、引数を調べる前に Enumerator を返す。読むのは回すとき（作ったあとに読んだ分は出ない）。`each` は `each_line` を
覚える（違いは `inspect` だけで、StringIO の `inspect` は番地が出るので対象外）。`enumrKinds` に `each_byte`・`each_codepoint` を足した。
`each_codepoint` はブロックつきも足した（位置の1文字の `ord`。位置が文字の途中なら `getc` と同じく対象外）。

StringIO の上の Enumerator は、回すたびに StringIO のいまの位置から読む。`to_a`・`map` などで使い切るのは CRuby と同じだが、外部イテレータは
違う。

- `next`・`peek`: CRuby の Fiber は読みかけの位置から続けるが、意味論は回し直して番号で値を探すので、値を飛ばす。受け手が StringIO なら
  意味論の対象外（`enumrNextOkE` の、受け手が Enumerator・Hash・配列でない枝）。前からあった `map`・`each_with_index` などの
  StringIO の Enumerator も同じ穴があったので、これで塞がる。Enumerator を重ねたもの（`each_char.with_index`）は内側の `%next_ok` が見る
- Lazy の `eager`: 前の決定の `%lazy_sio` を `%sio_src` にして、Lazy の段のほか、受け手が StringIO の Enumerator と、それを重ねた Enumerator、
  chunk・chunk_while・slice_when の段もたどる
- `rewind`: CRuby の `enumerator_rewind` は受け手が `rewind` を持てばそれも呼ぶ（StringIO なら位置が 0 に戻る）が、Spinel は呼ばない。
  受け手が StringIO なら意味論の対象外にした。受け手が Enumerator なら、CRuby に合わせて先にその `rewind` を呼ぶ（`arr.each.map` の
  `rewind` が内側の `arr.each` を巻き戻す。前は呼ばず、内側を外部イテレータとしても使うと CRuby と違う値だった。意味論の誤りの修正）。
  重ねた Enumerator のもとが StringIO なら、内側の `rewind` が対象外にする

### `binmode`（`strio_binmode`）

中身を `force_encoding("ASCII-8BIT")` にして自分を返す。CRuby は StringIO の `ptr->enc` も ASCII-8BIT にするので、読む値も ASCII-8BIT
（意味論は中身のエンコーディングで読むので同じ）。ASCII でない中身を読むのは、ほかの ASCII-8BIT の中身と同じく意味論の対象外。

- 書き込み・押し戻しは意味論の対象外（CRuby は中身を ASCII-8BIT のまま足すが、意味論のバイト列の String は `+` で繋げない）
- `string=` は意味論の対象外（CRuby の `strio_set_string` は `ptr->enc` を戻さないので、新しい UTF-8 の中身を ASCII-8BIT として読む）
- 閉じた StringIO の `binmode` は意味論の対象外にした（CRuby は閉じていても動く）。リテラルの中身は `force_encoding` が対象外にする

## 主張の変更

意味論を変えた枝を通る補題に前提を足した（どれも受け手が StringIO・Enumerator でないことで、既存の使い方ではいつも成り立つ）。

- `enum_rewind`（EnumPeekLemmas.lean）: 前提 `isAV r "StringIO" = false ∧ isAV r "Enumerator" = false` を足した（Enumerator の受け手では
  その `rewind` も呼ぶので、状態の変わり方が補題の結論と違う）
- `plain_nextOkNil`（EnumPrimLemmas.lean）: 前提 `isAV v "StringIO" = false` を足した

## Spinel との差（下書き）

- `Enumerator#rewind` が受け手の `rewind` を呼ばない（StringIO の位置が戻らず、重ねた Enumerator の内側も巻き戻らない）。
  reports/2026-12-21-enumerator-rewind-receiver.md

テストプログラム tests/programs/stringio_unget_enum.rb・enumerator_rewind_inner_spinel_bugs.rb、ランダム差分テスト harness/stringio_check.rb に `ungetc`・`ungetbyte`・ブロックなしの
`each_*`・`binmode` を足した。
