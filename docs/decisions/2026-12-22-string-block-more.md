# 書き換えできる String のブロックつきの gsub!・scan・split など（2026-12-22）

ユーザーの方針（対応範囲を広げる作業は2並列で進める。2026-12-21。範囲は `docs/coverage/features.md` の「未」「一部」から選び、
「実装範囲はおすすめで進めてよい」2026-12-02）に沿って、String の残りを広げた。基準は CRuby 4.0.4（string.c）と Spinel 3e1072e301。

## 調べたこと

docs/decisions/2026-12-16-string-to-c-sub-block.md では、書き換えできる String のブロックつきの `scan`・`split`・`gsub`・`sub!`・`gsub!`・
`unpack` を見送った。CRuby はブロックが受け手を書き換えると RuntimeError（`str_mod_check`）にするが、見ているのは長さと中身の置き場所
（ポインタ）で、伸ばしてから元の長さに戻しても例外になることがある。意味論のヒープには中身しかないので、「書き換えて元に戻した」がわからない。

| ブロックの中 | CRuby 4.0.4 | Spinel 3e1072e301 |
| --- | --- | --- |
| `gsub!`・`sub!`・`scan` で長さが変わる | RuntimeError | RuntimeError（引数のないブロックの `scan(文字列)` だけ例外にならない） |
| `gsub!` で長さが同じ（`v[0] = "H"`） | 例外なし | RuntimeError |
| `gsub`・`split` で長さが変わる | RuntimeError | 例外なし |

## 決めたこと

### 読んでいる間の印 `strLock`

`HeapObj` に構成子 `strLock : String → HeapObj` を足した。中身を読みながらブロックを呼ぶメソッドは、その間だけ受け手（とパターンの String）を
`strBuf` から `strLock` に変え、抜けるとき（例外・`break` でも）に戻す（`strLockO`）。読む側には同じ中身に見え（`strGet`）、書き換えると
`strBuf` に戻るので、同じ中身に戻したときも含めて「ブロックが書き換えたか」がわかる。

- 書き換えたら意味論の対象外。`gsub!`・`sub!`・`scan` で受け手の長さ（バイト）が変わったときだけ、CRuby も Spinel も RuntimeError
  （`string modified`）なので、そのとおりにする（`strLockBlk`）
- 同じ String の入れ子（`u.gsub!("a") { u.gsub("b") { ... } }`）は外側の印をそのまま使う
- 書き換えの回数を全部の String に持たせる案は、`strBuf` の形が変わって既存の証明がみな崩れるのでやめた

### メソッド

- 書き換えできる String の `scan`・`split`・`gsub`・`unpack`・`gsub!`・`sub!` のブロックつき（パターンは String か、ASCII の受け手への Regexp）。
  `gsub!`・`sub!` は、ブロックをみな呼んだ後に受け手を書き換えて受け手を返し、当たらなければ nil
- `scan(re)` のブロックで、組のある正規表現の `|a, b|`（組を1つずつ渡す）
- ブロックで `$~`・`$1` を読む `gsub`・`sub`・`gsub!`・`sub!`・`scan`。`harness/ast.rb` が、MatchData を1つ目の引数に渡す内部のメソッド
  （`%gsub_blk` など）の呼び出しに読み、ブロックの最初で `$~` に入れ、終わったら最後のマッチを入れる。ブロックの中で別のマッチをするもの・`break` で
  抜けるもの・Proc の中は読まない（Spinel は終わったあとの `$~` を入れ直さない）
- ブロックなしの `gsub!(pat)`、書き換えできる String のブロックなしの `gsub(pat)`（Enumerator）。回すときのいまの中身を読む。
  `gsub!` の Enumerator は `each { }`・`size`・`inspect` だけで、`to_a`・`with_index` などは意味論の対象外にした。CRuby はブロックの値（`to_a` なら
  nil）で置き換えて受け手から消すが、意味論の Enumerator はブロックの値を集める値に使っているので、そのままでは違う中身を書いてしまう。
  Spinel は置き換えをしない
- `Hash#fetch_values`・`Array#fetch_values` のブロックつき

### 意味論の誤りの修正

- `gsub`・`sub` のブロックの値は、呼ぶたびに文字列にする（CRuby の `rb_obj_as_string`）。前は最後にまとめて文字列にしていたので、
  `"hello".gsub("l") { buf << "x" }` のように同じ String を書き換えて返すブロックで、どの置き換えも最後の中身になっていた
- 書き換えできる String の Enumerator の `next`: CRuby の Fiber は始めたときの中身を読み続けるが、意味論は回し直していまの中身を読むので、
  途中で書き換えると違う値だった。最初の `next` のときの中身を Enumerator に覚え（`@%snap`。`rewind` が消す）、変わっていれば意味論の対象外にする。
  `gsub` の Enumerator の `next` はいつも意味論の対象外（書き換えできる String だけ）

## Spinel との差（下書き）

- `gsub`・`gsub!`・`sub!` のブロックの値つきの `break` が C のコンパイルエラー（reports/2026-12-22-gsub-block-break.md。string_block_break_spinel_bugs.rb）
- 上の表の RuntimeError の有無（reports/2026-12-22-gsub-block-modify-receiver.md。string_scan_modify_spinel_bugs.rb）
- ブロックなしの `gsub!`・`gsub` の Enumerator が置き換えをしない（reports/2026-12-22-gsub-enumerator-replace.md）
- `gsub` のブロックの中で別のマッチをすると、終わったあとの `$~` がそのマッチ（reports/2026-12-22-gsub-block-last-match.md）

## 残したもの

- `gsub!` の Enumerator の `with_index`・`to_a`（ブロックの値を2つに分ける必要がある）と、2引数の `upto` の Enumerator
- `gsub`・`split` で長さが変わる書き換え（CRuby は RuntimeError、Spinel は例外なし）

テストプログラム tests/programs/string_block_bang.rb・regexp_block_last_match.rb・fetch_values_block.rb・string_gsub_bang_enumr.rb・
string_mask.rb（仕様つき）と上の2本、ランダム差分テスト harness/str_block_check.rb。
