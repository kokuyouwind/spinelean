# 同じプログラムの中でつながるソケットを読む（2026-12-25）

## 決めたこと

[ファイルとパイプ](2026-12-25-program-files.md)の `FilePass` を、`require "socket"` のあるファイルにも使えるようにする。
ソケットの代わりのクラス（`harness/library_sources/sockets.rb`）と、ソケットだけの書き換え（`harness/source_rewrite_sockets.rb`）を足す。
`Eval.lean` は変えない。

```ruby
server = TCPServer.new("127.0.0.1", 0)               # 空いているポートの代わりの値を持つ、待つ側
client = TCPSocket.new("127.0.0.1", server.addr[1])  # server の待ち行列に入る
peer = server.accept
client.write("hi")                                   # peer が読む StringIO に書く
```

Spinel のソケットのテストの多くは、1つのプログラムの中で待つ側とつなぐ側の両方を作り、送った文を自分で受け取る。
このとき、外のネットワークは結果に出ない。代わりのクラスは、**このプログラムの中にいる相手だけ**につなぐ。

読むのは `TCPServer`・`TCPSocket`・`UDPSocket`・`UNIXSocket`・`UNIXServer`・`Socket`・`Addrinfo`・`Socket::Option` と、`IO.select`、
`Socket::AF_INET` などの整数の定数。

### 空いているポートの番号

`TCPServer.new("127.0.0.1", 0)` で決まるポートの番号は、動かすたびに違う。番号の代わりに `Port__sr` のオブジェクトを渡し、
つなぐ・比べる（`==` と、32768 より小さい整数との大小）・種類を聞く（`is_a?(Integer)`）だけに答える。番号そのものが
出力や計算に出る所では、対象外で止める。ファイルディスクリプタの番号（`fileno`）も同じ。
`+`・`<` などの演算は、書き換えて、代わりの値が来たら止める。`Integer` にあって代わりのクラスにないメソッドも止まる。
`pack`・`format`・`between?` など、代わりの値を渡すと違う答えになりうる呼び出しが文面にあるファイルは、書き換えない。

### 比べた案

| 案 | 採らなかった理由 |
| --- | --- |
| ポートの番号を、決めた整数（40000 など）にする | 番号が出力に出るプログラムで、CRuby と違う値を正しいと言ってしまう |
| ポートの番号を外の入力として渡す | 空いている番号を差分テストの側で決める仕組みが要る。番号が出るプログラムは少ない |

### 置いた前提

ファイルの前提（[2026-12-25-program-files.md](2026-12-25-program-files.md)）に加えて、次が成り立つときのもの。

1. **127.0.0.1 と UNIX ソケットの、同じプログラムの中の接続と送受信は、失敗しない。** 送った文は、次に読む時にはもう届いている。
   （TCP で小さい文を続けて書いたときの例外は [2026-12-29-format-subnormal.md](2026-12-29-format-subnormal.md)）
   UDP の文も、なくならず、送った順に届く
2. **ほかのプログラムが、このプログラムのポートや UNIX ソケットにつながない**
3. **空いているポートの番号は 32768 以上** で、同時に使っているものどうしは違う。開いたソケットのファイルディスクリプタは 3 以上
4. 定数の値、例外の文と番号、`sockaddr` のバイトの並びは、**Linux の CRuby 4.0.4** のもの

### 対象外で止めるもの

- 送る側が閉じていないのに、届いている分より多く読むこと、だれもつないでいない `accept`（CRuby は待ち続ける）
- 相手が読まずに閉じた後の読み書き（`ECONNRESET` になるかは順による）
- 書きすぎ（相手が読まないと CRuby が待ちうる量）
- `connect_nonblock` がすぐに終わるか、名前からアドレスを引くこと、`getsockopt` のバッファの大きさ
- `IO::EAGAINWaitReadable` が起きること（`exception: false` なら `:wait_readable` を返す）

## 書き換えないとき（ファイルの全体を元のまま残す）

- `for_fd`・`reopen`・`getifaddrs`・`ip_address_list`・`getnameinfo`・`tcp_server_sockets`、キーワード引数の `connect_timeout:`
- `Socket.const_defined?`・`defined?(Socket::X)`、`rescue IO::WaitReadable`
- `Thread`・`fork`・`Timeout` と一緒に使うもの、ソケットのクラスの開き直しと継承

## 確かめ方

- `harness/socket_check.rb`（`make check` の `socket-check`）: つながった2つのソケット（TCP・UNIX・`Socket`）と UDP に、書く・読む・のぞく・
  片側だけ閉じる・種類を聞くをランダムに並べ、CRuby・Spinel・意味論で比べる。CRuby が待ち続けない並びだけを作る。
  種を変えて流し、違いは残っていない
- テストに出てこない使い方を 208 通り、手で書いて比べた。違う値になる 12 通り（番号との計算、`addr.map(&:class)`、
  `String === getsockname`、`sync = false` の後の書き込みなど）を見つけて、対象外で止まるように直した。`sync = false` はパイプにもあった
- Spinel のテストで `require "socket"` があり、`Thread`・`spawn`・`Timeout`・`Fiber` を使わない 133 本: 一致 27、対象外 27、読めない 79、違う出力 0
- `tests/programs/socket_talk.rb`: CRuby・Spinel・意味論が一致する

`lean/SpinelSem/Specs/` の定理は作っていない。4 行のプログラムでも代わりのクラスの定義が大きく、全体の出力をカーネルに計算させると
メモリが 6 GB を超えて止まった。閉じ忘れの仕様（`Specs/CloseOnError.lean`）のように、メソッドごとの補題から組み立てれば書ける見込みがある。
