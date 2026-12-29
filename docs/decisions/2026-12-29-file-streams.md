# ファイル・標準入出力・プロセスの値の残りを読む（2026-12-29）

ファイル、標準入出力、プロセスの値（時計・番号・Signal の名前）で止まる Spinel のテストを、読む側（`harness/`）だけで減らす。
`Eval.lean` と定理の主張は変えない。

## 決めたこと

| 形 | 読み方 | ファイル（`harness/`） |
| --- | --- | --- |
| 区切りつきの `gets(sep, chomp: true)`、段落読み `gets("")`、`pread`・`pwrite`・`sysseek`、`set_encoding`・`external_encoding`・`binmode?`、StringIO との `IO.copy_stream` | 代わりの IO のメソッドを足す | `library_sources/files.rb` |
| ブロックなしの `f.each_char`・`File.foreach(p)` | 1つずつ読む Enumerator | 同上 |
| `[$stdout, file].each { \|io\| io.puts … }`、`$stdout, $stderr = a, b` | 標準出力も、代わりの IO のオブジェクトにする | `source_rewrite_files.rb`・`source_rewrite_streams.rb` |
| `class IO; def shout(x) = puts(x); end` | 代わりのクラスの続きとして読む。中の受け手のない `puts`・`gets` などは、開いたものへの呼び出し | `source_rewrite_files.rb` |
| `File.read(__FILE__)` | 読んだ文面を、はじめからあるファイルの中身にする | 同上 |
| `File::LOCK_EX`・`File::Constants::EXCL`・`IO::READABLE` など | Linux の値。`frozen?` などを尋ねるファイルでは、凍結した同じ文字列 | 同上 |
| `File.delete(x) if File.exist?(x)`・`Dir.mkdir(x) unless Dir.exist?(x)` | はじめに x があったかがわからなくても、文の後では同じになる | 同上 |
| `Process.clock_gettime(id, unit)` の id や unit が変数、`Process.clock_getres` | 動かすときに調べ、時計の列から読む | `source_rewrite_clock.rb`・`library_sources/process.rb` |
| `Process.times`・`Process.pid`・`$$`・`Process.ppid`・`Process::WNOHANG`・`Signal.signame`・`Signal.list` | 時間と番号は時計の列から、ほかは Linux の表 | `source_rewrite_process.rb`・`library_sources/process.rb` |

Spinel のテストで、対象外か読めないから一致になったものは 70 本（79a10c44 と比べた数。違う値になったものと、一致でなくなったものは 0 本）。

## 外の世界で変わる値

これまでの設計どおり、外の入力の列（`ProgramInput` の `clock`）から読む。新しい種類の入力は足さない。定理が1つの列について言うのは、
その値だったときのことだけになる。

- 時計と `Process.times` は、読むたびに列の先頭を取り出す。プロセス番号は、はじめに1度だけ取り出す
- `fileno` は、開いたファイルごとに1度だけ取り出す。`$stdout` と `$stderr` は 1 と 2
- `Process.uid`・`gid`・`getpgrp` は読まない。`Process.uid == Process.euid` のように、別々の列の値が、本物ではほぼいつも等しいため
- ファイルを使うプログラムの `Process.pid` は、これまでどおり名前の一部としてだけ読む

## 自分のソース

プログラムが `__FILE__` を開くなら、読んだ文面をそのファイルの中身にする。64 KiB を超えるファイルと、`require_relative` で合わせた文面は
読まない（合わせた文面は、もとの1つのファイルと違う）。中身を聞かず、あるかどうかだけを聞くプログラムには、文面を入れない。

## 開き直し

足すのがメソッドだけで、代わりのクラスの中の呼び出しに割り込まない名前のときだけ読む。`IO` に足した名前が `File` のメソッドにもあるとき、
`super`、`method_missing`、`to_s` などは読まない。

## 先読みと定数

`pos`・`flush` と、書けるファイルの `size` は、先読みを捨てる。その後の `sysseek` と `sysread` は動く（`fsync` は捨てない）。
区切りと上限の検査は、型、閉じているか、上限が 0 か、の順（区切りが nil なら、閉じているかより上限が先）。どれも CRuby 4.0.4 で測った。
`File::SEPARATOR` などの文字列の定数は、いつも凍結した文字列にする。

### 考えたほかの案

- `uid` を `euid` と同じ値にする: setuid のプログラムでは違う。読めるようになるテストは1本だけ
- `Process.clock_getres` を 1 ナノ秒と決める: ほとんどの Linux でそうだが、仮想の環境では違うことがある
- `File.exist?(x)` がはじめに false だと決める: 前に動かしたときのファイルが残っていれば違う値になる

## 残り

- シェルと外のコマンド、`fork`、`trap`、ファイルとスレッドを一緒に使うテスト（見送り）
- `next` を使う、ブロックなしの `each_char` など（メソッドの中の `Fiber.yield`）
- プロセス番号や一時フォルダの入った名前を、例外の文から取り除いて表示する形
- `module Kernel` を開き直すファイルと、`respond_to?(:puts)` を標準出力に尋ねるファイル
- 凍結（`freeze`）と StringIO を一緒に使うファイル
- `File::Constants` をほかのモジュールの中で開き直すファイル、File が自分で持つメソッド（`size` など）を `IO` に足してファイルも使うファイル、
  `reopen` とシステムコールの例外を一緒に使うファイル（書き換えると別の動きになるので、書き換えない）
