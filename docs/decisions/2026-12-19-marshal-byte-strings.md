# Marshal.dump の結果をバイト列の String にまとめる

日付: 2026-12-19

## 背景

バイト列の String（`HeapObj.byteStr`、docs/decisions/2026-12-19-byte-strings.md）と Marshal（`HeapObj.bin`、
docs/decisions/2026-12-19-marshal.md）は並行して作ったので、ASCII-8BIT の String を2つの形で持っていた。
`.bin` はバイトとそれが CRuby のものと同じと決まっているかの印を持ち、決まっていても `bytesize`・`size`・`length`・`inspect`・`==`
しか読めなかった。マージ後に1つにまとめると、両方の作業で約束していた。

## 決定

- バイトが決まる `Marshal.dump` の結果は `.byteStr .binary`。バイト列の String のメソッド（`bytes`・`getbyte`・`byteslice`・
  `valid_encoding?`・`encoding`・`==`・`inspect` など）がそのまま使える
- バイトが決まらない結果（ASCII だけの文字列などを含む値。意味論は ASCII だけの文字列のエンコーディングを区別しない）だけを `.bin bs`
  に残す。印の Bool はなくした。メソッドは意味論の対象外、`==` は相手が String でなければ false、String なら対象外
- `Marshal.dump` はバイト列の String も書く: ASCII-8BIT は `"` とバイト、壊れた UTF-8 は `I"`・バイト・`E` が true
  （CRuby 4.0.4 で確かめた）
- `Marshal.load` は、ASCII でない ASCII-8BIT の String を `.byteStr .binary`、正しくない UTF-8 を `.byteStr .utf8` で読む
  （前は意味論の対象外）。US-ASCII で ASCII でないものは対象外のまま
- Marshal の側の `binSendO`・`binInspect` は消した（`bytesInspect .binary` と同じ）

## 見送り

- 左辺か右辺がバイト列の String で、もう片方が文字列の値の `==`（`d == "\x04\b0"`）は `binopO` が `evalBinOp` に渡すので
  意味論の対象外のまま（#450 から）。`binopO` は多くの証明が開くので、別に直す
