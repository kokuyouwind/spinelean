# 同じプログラムの中でつながるソケットを読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-program-sockets.md](../../decisions/2026-12-25-program-sockets.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、同じプログラムの中でつながる TCP・UDP・UNIX ソケットと、`IO.select`、`Addrinfo` に広がった。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、次が加わる。

- `harness/library_sources/sockets.rb`: 代わりのクラス。送った文の届き方、片側だけ閉じたときの読み書き、例外の文、対象外で止める条件
- `harness/source_rewrite_sockets.rb`: 空いているポートの番号の代わりの値が、整数でないことの見える所に渡らないと判定すること、定数の値
- `harness/source_rewrite_errno.rb` の `EADDRINUSE`・`ENOTCONN` などの番号と文

ソケットを使うプログラムの定理は、次の前提の上で、元のプログラムについての定理になる。どれも Lean の主張には出てこない。

1. 127.0.0.1 と UNIX ソケットの、同じプログラムの中の接続と送受信は失敗せず、送った文は次に読む時にはもう届いている（UDP も、なくならず順に届く）
2. ほかのプログラムが、このプログラムのポートや UNIX ソケットにつながない
3. 空いているポートの番号は 32768 以上で、同時に使っているものどうしは違う。開いたソケットのファイルディスクリプタは 3 以上
4. 定数の値、例外の文と番号、`sockaddr` のバイトの並びは、Linux の CRuby 4.0.4 のもの

確かめているのは `harness/socket_check.rb`（`make check` の `socket-check`）。
