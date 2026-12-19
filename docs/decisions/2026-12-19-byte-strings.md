# バイト列の String: 壊れた UTF-8 と ASCII-8BIT（2026-12-19）

## 背景

docs/decisions/2026-12-17-utf8-strings.md（案 A）は、意味論の文字列 `.str` を Lean の `String`（いつも正しい UTF-8）のまま
ASCII でない文字に広げた。そのため、文字の途中で切る `byteslice`、`b`・`force_encoding` で作る ASCII-8BIT の文字列は意味論の対象外だった。

ユーザーの問い（2026-12-19）「文字列の取り違えやエンコーディングエラーはバグにつながりやすく、そういう証明をしたいケースもありそう。
意味論の対象外にしておくほうが、適正でないプログラムを弾けて便利なのか」に対して、対象外にすると正しく `byteslice` を使うプログラムも
証明できなくなるだけで、おかしなプログラムを弾く役目は「壊れた文字列を作らない」「エンコーディングエラーが起きない」を
定理にするほうが向いている、と答えた。ユーザーが次の方針を承認した: 文字列を「バイト列＋エンコーディング」で持ち、`byteslice` は
壊れた UTF-8 も作れる。`valid_encoding?` は値として返し、壊れた文字列で例外になるメソッドは CRuby に合わせて意味論でも例外にする。

## 調べたこと

CRuby 4.0.4 と Spinel 2026.10.25 で、`"あいう".byteslice(0, 4)` などの壊れた UTF-8 と `"é".b` の ASCII-8BIT に、`valid_encoding?`・
`bytesize`・`bytes`・`length`・`scrub`・`encoding`・`b`・`force_encoding`・`inspect`・`==`・`=~`・`upcase` などを当てた
（tests/utf8_probes/bytes.txt）。

- `byteslice`・`valid_encoding?`・`scrub`・`b`・`encoding`・`inspect`・`==` は Spinel も CRuby と同じ
- 壊れた UTF-8 で CRuby が例外にするもの（Spinel は例外にせず、そのまま進む。下書き reports/2026-12-19-broken-utf8-no-error.md）
  - `ArgumentError: invalid byte sequence in UTF-8`: `=~`・`match`・`match?`（文字列でも）・`scan`・`split`・`count`・`delete`・
    `squeeze`・`tr`・`tr_s`
  - `ArgumentError: input string invalid`: `upcase`・`downcase`・`capitalize`・`swapcase`・`casecmp?`
  - `Encoding::CompatibilityError: invalid byte sequence in UTF-8`: `strip`・`rstrip`
  - `EncodingError`: `to_sym`
- 例外にならないもの: `include?`・`index`・`start_with?`・`sub`・`gsub`（文字列の引数）・`reverse`・`chars`・`length`（正しくない所は
  1バイトを1文字に数える）・`+`（UTF-8 どうしは連結してから決まる。`"\xE3" + "\x81\x82"` は正しい `"あ"`）

## 決めたこと

### 表現

- `.str s` はこれまでどおり正しい UTF-8 の文字列（エンコーディングは UTF-8。ASCII だけのものは US-ASCII と区別しない）。
  既存の定理と補題は `.str` についてのものなので、そのまま残る
- 壊れた UTF-8 と ASCII-8BIT の文字列は、ヒープの新しい構成子 `HeapObj.byteStr (e : StrEnc) (bs : List Nat)` に置き、
  `.ref "String" a` で指す（書き換えできる String と同じ参照）。`StrEnc` は `utf8` と `binary` の2つ
- 新しく文字列を作るときは `mkBytesO`: エンコーディングが UTF-8 でバイトが正しければ `.str`、ほかは `byteStr`。
  したがって `byteStr .utf8 bs` はいつも壊れている。正しいかどうかは Lean のコアの `String.fromUTF8?`（`bytesUtf8?`）で決め、
  証明では `String` とバイトの対応をコアの補題で使える
- 文字の区切り（`inspect`・`length`・`scrub`）は CRuby の enc/utf_8.c の表を写した `u8Step`（ByteStrOps.lean）。
  RFC 3629 どおりで `String.fromUTF8?` と同じ範囲を正しいとする（差分テストで確かめる）

### 案と比べたもの

| 案 | 内容 | 採らなかった理由 |
| --- | --- | --- |
| `Value` に構成子を足す | 壊れた文字列も `.str` と同じく値にする | `Value` で場合分けする補題が多く、ヒープの構成子より書き直しが広がる |
| `.str` をバイト列にする | `String` をやめて `List UInt8`＋エンコーディング | 文字の操作の補題（7000 個以上）を作り直すことになる |
| ヒープの構成子（採用） | 既存の分岐の「当たらなかった側」に置く | `==`・`+` などで `.str` と組むときの分岐を足す必要がある |

### メソッド

- 作るもの: `byteslice(i)`・`byteslice(i, len)`（ASCII でない `.str`・書き換えできる String・バイト列の String）、`b`、
  `force_encoding("UTF-8" / "ASCII-8BIT" / "BINARY")`（書き換えできる String とバイト列の String。自分を書き換える。
  `.str` は値なので対象外）
- バイト列の String のメソッド（`byteStrSendO`）: `valid_encoding?`・`bytesize`・`length`・`size`・`ascii_only?`・`bytes`・
  `getbyte`・`byteslice`・`b`・`dup`・`encoding`・`inspect`・`eql?`・`force_encoding`・`scrub`（既定は U+FFFD、引数の文字列でも）。
  `==` は eqH（バイトが同じで、エンコーディングが同じか、どちらも ASCII だけなら等しい。CRuby の `rb_str_comparable`）
- 壊れた UTF-8 で例外になるメソッドは、上の一覧の例外にする（引数が文字列か正規表現のときだけ）
- `String#encoding` は、ASCII でない `.str` は UTF-8、バイト列の String はそのエンコーディング。ASCII だけの `.str` は
  US-ASCII と UTF-8 を区別しないので対象外
- ほかのメソッド、`puts`・式展開（出力は Lean の `String` なので壊れたバイトを持てない）、`.str` との `+`・`==`（`binopO` の分岐を
  増やすことになるので、この段階では見送り）は意味論の対象外

### Marshal との関係

並行の Marshal の対応は、`Marshal.dump` の結果をヒープの ASCII-8BIT の String `HeapObj.bin (bytes) (exact)` で持つ。
同じものを2つの表現で持たないよう、Marshal がマージされたら `.bin` をこの `byteStr .binary` にまとめる（exact の印はエンコーディングを
値に持つので要らなくなる見込み。スレッド間で合意済み）。

## 証明

`tests/programs/byte_truncate.rb` の `truncate_bytes(s, n)`（n バイト以内に、文字の途中で切らずに縮める）について、
どの UTF-8 の文字列 `s` と `n ≥ 0` でも、結果はいつも正しい UTF-8 の文字列（`.str`）で、そのバイトは `s` のバイトの先頭で、
長さは `n` バイト以内であることを示す（Specs/ByteTruncate.lean）。
