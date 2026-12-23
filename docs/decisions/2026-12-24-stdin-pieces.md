# 標準入力を1文字・バイト数・区切りで読む（2026-12-24）

標準入力を行ごとに読む形（docs/decisions/2026-12-23-stdin-env.md）に、行より細かく、または行と違う区切りで読む形を足した。
基準は CRuby 4.0.4 と Spinel 3e1072e301。`Eval.lean` は変えていない。

## 読めるようになったもの

受け手は `$stdin` か `STDIN`。

| 読み方 | 書き方 |
| --- | --- |
| 1文字 | `getc`・`readchar`・`each_char { }` |
| 1バイト | `$stdin.getbyte`・`readbyte`・`each_byte { }` |
| n バイト | `read(n)`（n が nil なら残り全部） |
| 区切りまで | `gets(sep)`・`gets(nil)`・`gets("")`（段落）・`gets(limit)` と、同じ引数の `readline`・`readlines`・`each_line { }`。`chomp: true` もつけられる |

`ARGF.gets` と `ARGF.readlines` にも、区切りと上限を渡せる。

## 決めたこと

標準入力は、いままでどおり「まだ読んでいない行の配列」で持つ。1文字や区切りで読んだ残りは、配列の先頭に戻す。
`gets` だけのプログラムの生成物は変わらない。

文字の途中で止まりうるもの（バイトで読むもの）が1つでもあるファイルでは、先頭の行を元のまま残し、読んだバイト数を `$__sr_pos` に持つ。
意味論は壊れた UTF-8 の文字列をつなげないので、配列の中の行をいつも正しい UTF-8 に保つためである。

| 案 | 長所 | 短所 |
| --- | --- | --- |
| 行の配列に残りを戻す（採用） | `gets` の仕様と同じく、残りの行の並びについて証明できる | 書き換えの定義が読み方の数だけ要る |
| 入力全体を StringIO にする | 定義が要らない | 位置の不変条件が要り、`gets` だけのプログラムと形が2つになる |

`read(n)` の値は、CRuby と Spinel では ASCII-8BIT になる。意味論が ASCII-8BIT の文字列で読めるメソッドは少ないので、値が ASCII だけで、
制御文字（`inspect` の書き方が変わる）を含まず、ファイルに encoding や同一性を調べる書き方がないときは、UTF-8 のままにする。

## 実測した挙動

| 書き方 | CRuby と Spinel の結果 | 扱い |
| --- | --- | --- |
| `read(n)` が文字の途中で止まったあとの `getc`・`gets`・`read` | 残りのバイトから続ける。`getc` は1バイトずつ返す | 読む |
| 同じところからの `gets(sep)`・`gets("")` | 残りのバイトから続ける | 意味論の対象外で止まる（文字の境目なら読む） |
| `gets(n)` の上限が文字の途中 | その文字の終わりまで読む | 読む |
| `gets("")` | 前と後ろの空行を読み捨てる | 読む |
| `gets(0)` | 終わりでも `""` | 読む |
| `readlines(0)`・`each_line(0)` | ArgumentError | 読まない |
| `STDIN.getbyte` | Spinel がコンパイルに失敗する（`$stdin.getbyte` は通る） | 読まない |
| `gets(",")`・`readline(",")`（受け手なし） | Spinel が断る | 読まない |
| `ARGF.read(n)` | Spinel は n を無視する | 読まない |
| `ARGF.each_line(sep)` | Spinel は区切りを無視する | 読まない |
| `ARGF.getc`・`ARGF.readchar` など | Spinel が断る | 読まない |
| `gets(1.5)`・`gets(:a)` | CRuby と Spinel で違う | 意味論の対象外で止まる |

## 確かめ方

- `harness/input_check.rb` に、文字で読むプログラム、バイトで読むプログラム、読み方をランダムに並べたプログラムを足した。
  制御文字の `inspect` の違いは、これで見つけた
- `harness/source_rewrite_check.rb` で、書き換えの前後が CRuby で同じに動くことを確かめる

## 実証

`tests/programs/stdin_strip_cr.rb` は、標準入力を1文字ずつ読み、`"\r"` を除いて出す。任意の標準入力について、出力は標準入力から
`"\r"` を除いたものになる（`Specs.StdinStripCr.program_output_input`）。前提はない。`$stdin.getc` は、引数があっても標準入力を読むからである。

## できないこと

- `ungetc`・`readpartial`・`gets(sep, limit)`・`read(n, buf)`
- 読んだ文字列をその場で書き換えるときの `read(n)` の値（意味論の対象外で止まる）
