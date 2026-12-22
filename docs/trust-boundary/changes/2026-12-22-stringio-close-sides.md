# StringIO を片側だけ閉じる・`(sep, limit)` の引数・残りのメソッド

docs/decisions/2026-12-22-stringio-close-sides.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`strBytesJoin_codeBytes`** | 0x80 以上の文字 `c` の符号位置から計算した UTF-8 のバイト（`ungetc(n)` の `sioCodeE` と同じ計算）を `append_as_bytes` に渡すと、ちょうど `c` 1文字になる（StrBytesJoinLemmas.lean） |
| `codeBytes_eq`・`bytesUtf8?_codeBytes`・`strBytesRaw_ints` | 上の補題（同じファイル） |

`sioCodeE` の式を評価すると `codeBytes` のバイトになることは定理にしていない（差分テストで確かめている）。

## 主張の変更

凍結した定理の主張は変えていない。

補題 `enumr_size_arr`（EnumrSizeLemmas.lean）・`enumr_size_range`（RangeSizeLemmas.lean）などの前提が使う定義 `enumrSizePats` は、
`enumrPlainSizeE` の `case` のパターンの写しなので、大きさが nil の組に `%sio_lines` を足した。前提 `caseSelect … enumrSizePats = .ok 9` を
満たす名前から `%sio_lines` だけが外れる（この名前については狭くなる）。`%sio_lines` は今回足した内部の名前で、StringIO の Enumerator にしか
付かない。Array・Range の Enumerator についての主張で使っている名前（`each`・`map` など）には影響しない。

## 意味論の範囲

StringIO の `close_read`・`close_write`・`closed_read?`・`closed_write?`、閉じた側の読み書きの IOError、`gets`・`readline`・`readlines`・
`each_line`・`each` の `(sep, limit)`、`each_entry`・`each_with_index`・`reverse_each`・`to_a`・`entries`・`to_h` の引数、`inject(op)`・`reduce(op)`、
ASCII でない Integer の `ungetc`、`fileno`・`pid`・`internal_encoding`・`external_encoding` を足した。String の `append_as_bytes` は、つないで正しい
UTF-8 になる 128 以上のバイトも扱う。

意味論の誤りを4つ直した: `string=` が閉じた StringIO を開き直していた。位置が終わりの閉じた StringIO の `each_*` が例外にならなかった。
Enumerable のメソッドに `each` の引数を渡すと ArgumentError にしていた。
`each_char` の Enumerator の `size` が文字の数だった（CRuby は nil）。受け手が StringIO の `map` などの Enumerator の `size` も対象に入れた。

テストプログラム tests/programs/stringio_close_sides.rb・stringio_enumerator_new_spinel_bugs.rb、ランダム差分テスト harness/stringio_check.rb。

## 信頼する基盤

`harness/ast.rb` が、上のメソッドの名前と、引数とブロックの両方をもつ `each`・`each_with_index` を読むようにした。
