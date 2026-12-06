# 下書き: `Integer#chr` の文字列のエンコーディングが CRuby と違い、制御文字の `inspect` が変わる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階34（2026-12-01、docs/decisions/2026-12-01-common-builtins.md）で `Integer#chr` を意味論に入れるとき、CRuby と比べた。
> 意味論では、名前のない制御文字（0〜6・14〜26・28〜31・127）と 128〜255 の `chr` を意味論の対象外にしている。
> バグというより、Spinel が文字列のエンコーディングを UTF-8 だけで扱うことによる仕様差の可能性が高い。README に書かれていなければ確認を兼ねて出す。
> 束: T12・優先度: C

---

## `Integer#chr` returns a UTF-8 string, so `inspect` of control characters differs from CRuby

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p 0.chr          # CRuby: "\x00"    Spinel: "\u0000"
p 1.chr          # CRuby: "\x01"    Spinel: "\u0001"
p 127.chr        # CRuby: "\x7F"    Spinel: "\u007F"
p 0.chr.encoding # CRuby: #<Encoding:US-ASCII>   Spinel: #<Encoding:UTF-8>
```

In CRuby, `Integer#chr` without an argument returns a US-ASCII string for 0..127 (ASCII-8BIT for 128..255),
and `String#inspect` of a US-ASCII string escapes unnamed control characters as `\xNN`.
Spinel returns a UTF-8 string, so they are escaped as `\uNNNN`.
Printable characters and the named escapes (`\a \b \t \n \v \f \r \e`) agree, and `200.chr.inspect` (`"\xC8"`) also agrees.
