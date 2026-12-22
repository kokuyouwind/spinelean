# String の正規化（unicode_normalize）と、ASCII でない文字列の書記素（2026-12-22）

ユーザーの方針（対応範囲を広げる作業を並列で進める。2026-12-22。範囲は `docs/coverage/features.md` の「未」「一部」から選び、
「実装範囲はおすすめで進めてよい」2026-12-02）に沿って、String の `unicode_normalize`・`unicode_normalize!`・`unicode_normalized?` を足した。
同じやり方で表を作れる、ASCII でない文字列の `grapheme_clusters`・`each_grapheme_cluster`（2026-12-18 に見送ったもの）も入れた。
基準は CRuby 4.0.4（lib/unicode_normalize と Onigmo、Unicode 17.0.0）と Spinel 3e1072e301。

## 決めたこと

- **表は固定した CRuby から作る。** `harness/unicode_norm_tables.rb` が、正規化の表を CRuby の `unicode_normalize/tables.rb` の定数から、
  書記素の分類を Onigmo の `\p{Grapheme_Cluster_Break=…}`・`\p{Extended_Pictographic}`・`\p{InCB=…}` から取り、
  `lean/SpinelSem/UnicodeNormData.lean`（生成物）に書き出す。`make check` の `unicode-norm-tables` が照合する
- **手順は Unicode の規則で書く。** CRuby は、変わりうるところを正規表現で切り出してから正規化し、書記素は Onigmo の `\X` で分ける。
  意味論は、正規化は UAX #15 の「分解・並べ替え・合成」を、書記素は UAX #29 の隣どうしの規則を、文字の並び全体に使う
  （`UnicodeNormOps.lean`）。生成器が同じ手順の Ruby の関数で、全部の文字、合成の組の全部、書記素の分類の3つ組の全部、乱数の文字列
  （作り直すとき 30 万個、照合のとき 6 万個）について CRuby と同じ結果になることを確かめてから書き出す
- **並べ替えの切り方は CRuby に合わせる。** 下の「CRuby の正規化の癖」
- ASCII だけの文字列は、表を引かずにそのまま返す（どの形でも変わらない）
- 引数は Symbol の `:nfc`（省いたとき）・`:nfd`・`:nfkc`・`:nfkd`。ほかの Symbol と String（`"nfc"` も）は ArgumentError
- 壊れた UTF-8 の文字列は ArgumentError（`invalid byte sequence in UTF-8`）、ASCII-8BIT の文字列は Encoding::CompatibilityError

## CRuby の正規化の癖

U+0F73・U+0F75・U+0F81（チベット文字の母音記号）は、結合クラスが 0 なのに、分解すると結合文字2つになる。CRuby は、分解する前の文字の
結合クラスで文字列を切ってから並べ替えるので、これらが前の結合文字を越えて並ばない。

| | `"\u01D9\u0F73".unicode_normalize(:nfd)` | もう一度 NFD |
| --- | --- | --- |
| Unicode の規則（UAX #15。Python の unicodedata で確かめた） | 0055 0F71 0F72 0308 030C | 変わらない |
| CRuby 4.0.4・Spinel 3e1072e301・意味論 | 0055 0308 030C 0F71 0F72 | 0055 0F71 0F72 0308 030C |

CRuby では「NFD を2回しても同じ」がいつもは成り立たない。Spinel は CRuby と同じ結果なので、Spinel のバグの下書きは作らない。
定理は、この3文字（NFKD では、互換分解にこれが出る U+0F77・U+0F79 も）を含まない文字列について述べる。

## ASCII だけの文字列と US-ASCII

意味論は、ASCII だけの文字列が UTF-8 か US-ASCII（`Integer#to_s` などの結果）かを区別しない。CRuby の `unicode_normalize` は
US-ASCII なら引数を調べずに受け手そのものを返し、UTF-8 なら新しい String を返す。違いが見える次の2つは意味論の対象外にした。

- ASCII だけの文字列に、正しくない形を渡す
- String を書き換えるプログラムで、ASCII だけの文字列の `unicode_normalize` の結果を変数などにしまう（`harness/fresh_strings.rb` が
  `%fresh` で包む位置）

## 見送ったこと

- 壊れた UTF-8 の文字列の書記素
- ブロックつきの `sort` で、ブロックが2つの値の差でなく1つ目の値だけを返すもの（features.md の `sort { |v| v }`）。比べ方が順序に
  なっていないので、結果が libc の並べ替えの手順で決まる

テストプログラム tests/programs/unicode_normalize.rb・unicode_normalize_bang.rb・unicode_normalize_broken.rb・unicode_normalize_twice.rb・
grapheme_clusters_unicode.rb・text_key.rb（仕様つき）、表の文字を全部通す tests/utf8_probes/norm_all.txt、ランダム差分テスト
harness/unicode_norm_check.rb。

## 読み込みの仕組みが尋ねる名前

CRuby は正規化のライブラリを最初の呼び出しで読み込み、読み込みの仕組みが `load_iseq` と `translate` に応答するかを尋ねる。
トップレベルにこの名前のメソッドを定義しても呼ばれないことを `tests/programs/unicode_normalize_loader_names.rb` で確かめたので、
`TOP_RESERVED`（トップレベルに定義させない名前）には足さず、`harness/implicit_calls_probe.rb` が記録を始める前に読み込んでおく。
