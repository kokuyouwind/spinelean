# Marshal.dump の結果をバイト列の String にまとめる

docs/decisions/2026-12-19-marshal-byte-strings.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`marshalDumpO_ints`** | 結果の String を `.byteStr .binary (mIntArrBytes xs)` に（MarshalLemmas） |
| **`marshalLoadO_ints`** | 前提を `marshalSrc` で書き、バイト列の String と `.bin` のどちらから読んでもよい形に（MarshalLemmas） |
| **`deep_copy_call`** | 途中に置く String を `.byteStr .binary (mIntArrBytes xs)` に（Specs/MarshalDeepCopy、tests/programs/marshal_deep_copy.rb） |
| **`binEq_noOut`** | `binEq` の形が変わったので証明を書き直した（BlockRunLemmas） |
| **`HeapObj.eq_of_beqNP`** | `.bin` どうしの場合を足した（SpecSupport） |

## 主張の変更

`marshalDumpO_ints`・`deep_copy_call` は、置く String の表し方を `.bin bs true` から `.byteStr .binary bs` に変えた（同じ
ASCII-8BIT の String のバイトで、`.bin` の構成子の引数が変わったので前の主張は書けない。弱めても強めてもいない）。
`marshalLoadO_ints` は前提を `st.heap[a]? = some (.bin (mIntArrBytes xs) ex)` から
`marshalSrc st.heap (.ref "String" a) = some (mIntArrBytes xs)` にした（`.bin`・`.byteStr` のどちらも満たすので一般化）。

## 意味論の範囲

- バイトが決まる `Marshal.dump` の結果に、バイト列の String のメソッドがすべて使えるようになった（前は `bytesize`・`size`・`length`・
  `inspect`・`==` だけ）
- `Marshal.dump` がバイト列の String（ASCII-8BIT と壊れた UTF-8）を書く。`Marshal.load` が ASCII でない ASCII-8BIT と壊れた UTF-8 の
  String を読む（前はどちらも対象外）
- バイトが決まらない結果（`.bin`）の `inspect`・`bytesize` などは対象外のまま
- 差分テスト: `tests/utf8_probes/bytes.txt` に Marshal の 20 式を足した（152 式、読めない 6、意味論が CRuby と一致 116、対象外 30、
  意味論が違う 0）。`marshal-check` も一致
