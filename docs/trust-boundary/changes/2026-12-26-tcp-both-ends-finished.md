# 両側が書き終えた TCP ソケットを、つながっていないものとして読む

関係する決定: docs/decisions/2026-12-25-program-sockets.md

main の全体チェック（種 122616 の `socket_check.rb`）が見つけた誤りを直した。

## 主張の変更

変えていない。Lean のファイルは触っていない。

## 信頼する基盤

- `harness/library_sources/sockets.rb`: TCP の両側が `close`・`close_write`・`shutdown` で書き終えた後と、相手が読み残して閉じた後は、
  `peeraddr`・`remote_address`・`getpeername`・`shutdown` が `Errno::ENOTCONN` になる。前は、つながっているときと同じ値を返していた。
  片側だけが書き終えたときと、自分の `shutdown(:RD)` だけのときは変わらない。UNIX ソケットも変わらない
- 同じファイル: `close_write` の後の `send` は、IOError ではなく `Errno::EPIPE` になる
- 同じファイル: 相手が読み残して閉じた後の書き込みは、最初の1回だけ ECONNRESET になるので、対象外で止める。閉じた UNIX ソケットへの空の `send` も止める
- 確かめ方: `harness/socket_check.rb` が、閉じ方12通りと TCP・UNIX の組み合わせの後で、つながりを聞く呼び出しをいつも比べる
- `harness/thread_check.rb`: 書き換える文字列を `+"abc"` で作る。Spinel ではリテラルが凍結しているので（Spinel の docs/limitations.md）、
  リテラルのままだと違いとして出る
