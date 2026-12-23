# 正しくない UTF-8 のリテラルと、バイト列の String のメソッド（2026-12-24）

ユーザーの方針（対応範囲を広げる作業を並列で進める。2026-12-22。「実装範囲はおすすめで進めてよい」2026-12-02）に沿って、
[ASCII だけの String の encoding](2026-12-23-string-encoding.md) で意味論の対象外に残した形を読めるようにした。
基準は CRuby 4.0.4 と Spinel 3e1072e301。

## 調べたこと

Spinel のテストで、String の encoding にかかわる理由で止まるものを数えた。

- いちばん多いのは「UTF-8 として正しくない文字列のリテラル」（`"\xFF"`）で、最初に止まる理由になるものが 95 本、それだけが理由のものが 60 本
- `join` の結果や例外の `message` の `encoding` を調べるものは数本だけ
- リテラルを読めるようにすると、次は ASCII-8BIT の String への `<<`・`+`・`join`・`unpack`・`chars` などで止まる

そこで、リテラルとバイト列の String のメソッドを先に進め、`join`・`inspect`・`chr` の `encoding` をそのあとに足した。

## 決めたこと

### リテラル

`"\xFF"` は、バイトを並べた `nil.%conv("%bytes", 255)` に読む。評価するたびに、ヒープに新しいバイト列の String（`HeapObj.byteStr .utf8`）を置く。
正しい UTF-8 のリテラルは今までどおり `Value.str` なので、既存の仕様は変わらない。

CRuby のリテラルは（警告つきで）書き換えられ、Spinel のリテラルは凍結している。どちらとも言えるように凍結の印を2重につけて置き（`isByteLit`）、
書き換えるメソッドと `frozen?` は意味論の対象外にする。`+"\xFF"`・`"\xFF".dup` は書き換えられる新しい String になる。

### バイト列の String のメソッド

- 連結（`+`・`<<`・`concat`・`join`・式展開）は、エンコーディングを `encJoin`（CRuby の `rb_enc_compatible`）で決める。合わなければ
  `Encoding::CompatibilityError`
- 文字の操作（`chars`・`reverse`・`[]`・`index`・`split`・`tr` など）は、正しくないバイトを、使われない文字（U+10FF00 からの私用の文字）に写した文字列で
  既存の `.str` のメソッドを呼び、結果のバイトを元に戻す。元の文字列にその文字が入っているときは意味論の対象外にする。CRuby が壊れた文字列で
  例外にするメソッドや、写しでは結果の変わるメソッドは、名前の一覧（`byteMapBinNames`・`byteMapBadNames`）で外す
- 写しに呼ぶのは組み込みのメソッドだけ。このファイルで足した String のメソッドは写しには届かない

別の案は、メソッドごとにバイト列の定義を書くこと。CRuby の表の判定（文字の区切り・大文字と小文字）を2回書くことになるので見送った。

### ASCII だけの String に、128 以上のバイトを足す

`s.append_as_bytes(0xE9)`・`s.setbyte(0, 0xFF)`・`s << 233` の結果は、s が UTF-8・US-ASCII・ASCII-8BIT のどれかで変わる。意味論の `.str` は
区別を持たないので、`harness/string_encoding.rb` が s を UTF-8 の String と言い切れるときだけ、`s.%utf8("append_as_bytes", 0xE9)` に読む。
言い切れなければ意味論の対象外。

### join・inspect・chr の encoding

解析（`harness/string_encoding.rb`）に次を足した。

- 「その場で作った、要素がどれも String の配列」の印（`:strs`）。`split`・`chars`・リテラルから作り、`map { |x| x.upcase }`・`select`・`sort` などで保つ。
  変数に入れたら、後から別の要素が入りうるのでただの配列にする。この印の配列の `join` は、空でなければ UTF-8（空の配列なら US-ASCII なので、空の結果は
  意味論の対象外のまま）
- `[a, b].join(sep)`: 最初の要素が UTF-8 の String なら UTF-8、要素も sep も数か US-ASCII なら US-ASCII
- 文字列の `inspect`: UTF-8 のロケールで起動するという前提（`ARGV` と同じ）のもとで UTF-8
- `n.chr`: 128 未満は US-ASCII、128 以上は ASCII-8BIT（値が持っている）。`n.chr("UTF-8")` は UTF-8

## 意味論の対象外のまま残るもの

- 例外の `message` の `encoding`。CRuby では例外を作った C の関数ごとに違い（NoMethodError は US-ASCII、ZeroDivisionError は ASCII-8BIT、
  `raise "x"` は渡した String のもの）、Spinel のテストで使うものがほとんどない
- 変数に入れた配列の `join`、Struct の `inspect` など
- 壊れた文字列への正規表現、`each_codepoint`、`pack`

## 確かめ方

- `make check` の `byte-str-check`（`harness/byte_str_check.rb`）: 受け手と引数にバイト列の String を入れたランダムな呼び出しを、CRuby・Spinel・意味論で
  比べる。Spinel が CRuby と違う形は、`--cruby-only` で CRuby とだけ比べる
- `string-encoding-check` の `--analysis` に、`join`・`inspect`・`chr` の形を足した
- `tests/programs/byte_literals.rb`・`byte_append_utf8.rb`・`string_encoding_join.rb`・`byte_rebuild.rb`

ランダムな差分テストで、前からある意味論の誤りも見つけて直した: 先頭が壊れた文字列の `strip` は ArgumentError、`Marshal.load` の負の長さは
「negative string size」などの ArgumentError。
