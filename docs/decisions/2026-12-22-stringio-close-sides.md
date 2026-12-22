# StringIO を片側だけ閉じる・`(sep, limit)` の引数・残りのメソッド（2026-12-22）

ユーザーの方針（対応範囲を広げるスレッドは、`docs/coverage/features.md` の「未」「一部」から選ぶ。2026-12-11）と、「実装範囲はおすすめで進めてよい」
（2026-12-02）に沿って、StringIO の残りを広げた。基準は CRuby 4.0.4（stringio 3.2.0）と Spinel 3e1072e301。
Value・HeapObj・Expr に構成子は足していない。評価の規則（`eval`）も変えていない。変えたのは StringIO の表（`sioMethods`）、`enumrKinds`
（末尾に内部の `%sio_lines`）、Enumerator の `size`、String の `append_as_bytes`。

## 調べたこと

前の決定（docs/decisions/2026-12-17-stringio.md）では、閉じた StringIO の読み書きを Spinel が例外にしなかったので意味論の対象外にした。
固定を上げた Spinel 3e1072e301 は、閉じた側の読み書きを CRuby と同じ IOError にする。約 65 の操作を、読む側だけ・書く側だけ・両側を閉じた
StringIO に試し、値・メッセージ・その後の位置が下の「Spinel との差」のほかは同じことを確かめた。

前の意味論には誤りが2つあった。どちらも直した。

- `string=` が閉じた StringIO を開き直していた。CRuby も Spinel も、閉じたまま（`strio_set_string` が戻すのは中身の String が書けるかだけ）
- `each_char`・`each_byte`・`each_codepoint`・`each_line` は、閉じていても位置が終わりなら何もせずに自分を返していた。CRuby は IOError

## 決めたこと

### 閉じた側

- `@closed` の代わりに、読む側 `@cr` と書く側 `@cw` を持つ。`close` は両方、`close_read`・`close_write` は片方を閉じて nil。`closed?` は両方
- 閉じた側の操作は IOError（"not opened for reading"・"not opened for writing"）。両側とも閉じた `seek` は "closed stream"
- `ungetc`・`ungetbyte` は読む側だけを見る（書く側が閉じていても押し戻せる）。`pos=`・`rewind`・`size`・`string` などはどちらも見ない
- `puts([])` のように何も書かないものは、閉じていても nil。引数なしの `write` は 0
- 書く側が閉じているときに `to_s` が利用者のメソッドになりうる値を書くのは意味論の対象外（`to_s` を呼ぶ順の検査をしていない）
- `each_char` などはブロックの中で読む側を閉じると、次に読むところで IOError
- 書き換えのない値 `.str` の上の `close_write`・`closed_write?` は意味論の対象外。CRuby は凍結した String の上の StringIO を書けないものとして作るが
  （`closed_write?` が true、`close_write` が IOError）、`.str` は凍結しているかを区別しない。`StringIO.new(+"...")` と書けば扱える
- 書く側だけを閉じた後の `binmode` は意味論の対象外（中身の String は UTF-8 のまま、読む値だけが ASCII-8BIT になる。`inspect` が違う）。
  ランダム差分テストが見つけた

### `(sep, limit)`（`prepare_getline_args`・`strio_getline`）

- `gets`・`readline`・`readlines`・`each_line`・`each` は `(sep)`・`(limit)`・`(sep, limit)` を受ける。上限はバイト数で、文字の途中なら
  その文字の終わりまで延ばす。負と nil は上限なし。`gets(0)`・`readline(0)` は `""`、`readlines(0)`・`each_line(0)` は ArgumentError
- Enumerable の `each_entry`・`each_with_index`・`reverse_each`・`to_a`・`entries`・`to_h` は引数を `each` に渡すので、`each_line(sep, limit)` の
  Enumerator を作ってそのメソッドを呼ぶ。前は引数を渡すと ArgumentError にしていた（CRuby は受け取るので誤り）
- ブロックなしの `each_line(sep, limit)` は、組 `[sep, limit]` を内部のメソッド `%sio_lines` に渡す Enumerator
- ブロックなしの `each_entry`・`reverse_each` は、StringIO を受け手に、組 `[sep, limit]` を内部のメソッド `%sio_entry`・`%sio_rev` に渡す
  Enumerator。`each_with_index` は `%sio_entry` の Enumerator の `with_index`。受け手が StringIO なので、回した後の値は元の StringIO で、
  `size` はバイト数（Enumerable のメソッドの大きさの関数が受け手の `size` を呼ぶ）。`each_line`・`each_char`・`each_byte`・`each_codepoint` は
  `RETURN_ENUMERATOR` なので `size` は nil（前は `each_char` の `size` が文字の数だった。CRuby と違う誤り）
- ブロックなしの `each`・`each_line` は、Enumerator を作る前に読む側を確かめる（`strio_each`）。閉じていれば上限が 0 でも IOError。`each_char`・
  `each_entry`・`map` などは作るだけで、閉じているかは回すときに分かる
- 段落の区切り `""` と `chomp:` は意味論の対象外のまま

### ほか

- `inject(op)`・`reduce(op)`（op は String か Symbol）: 行が1つ以下なら op を呼ばないので、どの名前でもよい。2つ以上なら `+` だけ
- `ungetc(n)` は ASCII でない文字の符号位置も受ける。UTF-8 のバイトを式で計算して `append_as_bytes` で文字にする。そのために `append_as_bytes` を、
  引数をつないだものが正しい UTF-8 なら 128 以上のバイトも受けるように広げた。計算が正しいことは `strBytesJoin_codeBytes` で示した。
  サロゲート・負の数・int の外は意味論の対象外のまま（CRuby と Spinel で違う）
- `fileno`・`pid`・`internal_encoding` は nil。`external_encoding` は `binmode` の後なら ASCII-8BIT、ほかは中身の `encoding`（ASCII だけの String の
  `encoding` は意味論の対象外なので、`docs/coverage/features.md` の試し書きは「未」のまま）

## Spinel との差

次の4つは意味論の対象外にした。

- `each_line` は、CRuby では読む側が閉じているかを初めに1度だけ確かめ、Spinel は行ごとに確かめる。ブロックの中で閉じると CRuby は最後まで読み、
  Spinel は IOError
- 読む側を閉じた StringIO への `ungetc(nil)`・`ungetbyte(nil)` は、CRuby が IOError、Spinel は nil
- 読む側を閉じた StringIO への `each_line(0)` は、CRuby が IOError、Spinel は ArgumentError
- 凍結した String の上の StringIO は、CRuby では初めから書く側が閉じていて、Spinel では開いている

Enumerator を作るところは、意味論を CRuby に合わせた（Spinel のバグとして扱う）。Spinel は、閉じた StringIO でも `each`・`each_line` の
Enumerator を作れる。`map`・`each_entry`・`reverse_each` などは、作るときに終わりまで読んでしまい、位置が進む（閉じていれば作るときに IOError）。
その Enumerator は読んだ行の配列の上のものなので、`size` と回した後の値も違う。
テストは tests/programs/stringio_enumerator_new_spinel_bugs.rb、下書きは reports/2026-12-22-stringio-enumerator-eager.md（束 T64・優先度 S）。

対象外にした4つの下書きは reports/2026-12-22-stringio-closed-side-checks.md（上の3つ）と reports/2026-12-22-stringio-frozen-write-side.md（最後の1つ）。どちらも束 T64・優先度 B。

テストプログラム tests/programs/stringio_close_sides.rb、ランダム差分テスト harness/stringio_check.rb に、片側を閉じる操作・上限・引数つきの
Enumerable・ASCII でない `ungetc` を足した。
