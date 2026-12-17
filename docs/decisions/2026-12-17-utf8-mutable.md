# 配列を作る String のメソッドとバイト、書き換えできる String も UTF-8 にする（段階 U3、2026-12-17）

docs/decisions/2026-12-17-utf8-args.md の続き（案 A。`Value.str` は Lean の `String` のまま）。U2 で見送った、配列を作る String の
メソッドの String の引数と、書き換えできる String（ヒープの `.strBuf`）のメソッドの「ASCII だけ」を外す。

## 決めたこと

- `partition(t)`・`rpartition(t)`・`scan(t)`（ブロックつきも）・`lines`・`lines(sep)`・`each_line`・`each_line(sep)` は、t・sep・レシーバが
  ASCII でなくてもよい（`strNewElems`・`strLinesArg`・`strBlockItems`）。どれも文字の並びで探して分ける。CRuby はバイトの並びで探すが、
  正しい UTF-8 の文字列どうしでは、バイトの並びで当たるのは文字の境目だけなので、結果は同じ
- 書記素（`grapheme_clusters`・`each_grapheme_cluster`）と正規表現の `partition`・`rpartition`・limit つきの `split` は ASCII の文字列だけのまま
  （`strNewElemsAscii` に分けた。書記素は結合文字などの規則が要る。正規表現は `RegexOps.lean` の文字クラスが ASCII 前提）
- `bytes`・`each_byte` は UTF-8 のバイト（`strByteVals`。`strBytes` は `toUTF8` のバイト）、`codepoints`・`each_codepoint` は文字の番号を渡す。
  ASCII の文字列では両方とも文字の番号の並びになる（`strBytes_ascii` で証明した）
- 書き換えできる String の `each_byte`・`bytes` は、毎回いまの中身の UTF-8 の i 番目のバイトを読む（CRuby の `rb_str_enumerate_bytes`）。
  `each_codepoint`・`codepoints` は、呼んだときの中身が ASCII ならいまの中身のバイトを読みながら、そうでなければ呼んだときの中身の
  文字の番号を回す（CRuby 4.0.4 の `rb_str_enumerate_codepoints` は、1バイトの文字だけの文字列なら `rb_str_enumerate_bytes` を呼び、
  そうでなければ `rb_str_new_frozen` の複製を読む。`b = +"ab"; b.each_codepoint { |c| b << "é" if c == 97 }` は 97 98 195 169 を渡す）
- 書き換えできる String の `slice!(t)` と、`sub!(t, r)`・`gsub!(t, r)` が t を見つけないときに nil を返す判定は、ASCII でなくてもよい
- ブロックの中で中身が ASCII でなくなった `each_byte` を意味論の対象外にしていた `refAsciiEndO` は、いつも自分を返す `refBytesEndO` にした

## 見送ったこと

- `upcase!`・`downcase!`・`capitalize!`・`swapcase!` と ASCII でない文字の大文字・小文字（U4）
- `succ!`・`next!`（CRuby は UTF-8 のバイト列で桁を運ぶ。U1 と同じ）
- `s << n` の 128 以上の Integer（`String.new` は ASCII-8BIT なので、結果がエンコーディングで変わる。案 C）
- `split(t, limit)` の t が ASCII でないとき（Regexp.escape した正規表現で計算しているため。正規表現の UTF-8 と一緒に開ける）
- 書き換えできる String のブロックつきの `scan`・`split`・`gsub`（U2 までと同じく、CRuby の `str_mod_check` を写していない）
