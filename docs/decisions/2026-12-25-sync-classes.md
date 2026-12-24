# `SizedQueue`・`ConditionVariable`・`Monitor` と、いくつものスレッドが書き込む入れ物を読む（2026-12-25）

[2026-12-24-thread.md](2026-12-24-thread.md) の続き。どの順に切り替わっても結果が同じだと言えるファイルだけを読む、という決まりは変えない。
`Eval.lean` と定理の主張も変えない。

## 1. 同期のクラス

`SyncPass`（`harness/source_rewrite_sync.rb`）が、次を spinelean の Ruby で書いた代わりのクラス（`harness/library_sources/sync.rb`）にする。

- `SizedQueue`・`ConditionVariable`・`Monitor`・`MonitorMixin`・`Monitor#new_cond`
- `Queue`・`Mutex` のうち、意味論にない使い方: `pop(timeout: t)`・`push(x, timeout: t)`、`Queue.new(1..3)`、`Mutex#sleep`、`is_a?`・`when` でのクラスの比べ方

代わりのクラスは、いま動いているスレッドが待たずに済む動きだけを写す。ほかのスレッドを待つところ（いっぱいの `SizedQueue` への `push`、時間を決めない `wait`、
ほかのスレッドが持つロック）は意味論の対象外で止める。時間を決めた待ちは、起こすスレッドがないので、時間切れの値を返す。
スレッドがあるファイルでは、この後の `ThreadPass` が代わりのクラスを自作のクラスと同じに調べるので、独立なスレッドの間で受け渡しに使うと読まない。

`require "monitor"` だけのファイルに使っていた `library_sources/monitor.rb` は、これに置き換えて消した。
前のものは、持っていない `Monitor` の `exit` のメッセージが `current thread not owner` で、CRuby 4.0.4 の `current fiber not owner` と違っていた。

`Time`・`Process.clock_gettime`・`trap`・`Timeout` を使うファイルと、`Fiber` の中でロックを使うファイルは書き換えない。待った時間やロックの持ち主が見えるため。

## 2. いくつものスレッドが書き込む入れ物

独立なスレッド（2026-12-24-thread.md の 2）に、次の4つを許す（`harness/source_rewrite_thread_shared.rb`）。

| 形 | 順によらない理由 | 動かしながら確かめること |
| --- | --- | --- |
| `out[i] = x`・`out[i] += x` | どの番号も、触るスレッドは1本だけ | どの番号をどのスレッドが触ったかを覚え、2本目が触ったら止める。配列の外の番号と Hash も止める |
| 同じ `Mutex` の中の `h[k] += x` | 負でない Integer の和は、足す順によらない | `k` がもうあること、値が負でない Integer で和が 2^62 未満なこと |
| 同じ `Mutex` の中の `out << x` | 後で使うのが、並びによらない値（`sort`・`size`・`count`・`sum`・`min`・`max`・`empty?`・`any?`）だけ | 中身が全部 Integer か、全部 String か、全部 Symbol なこと |
| 1本の本体だけが読み書きする、外のブロックの引数や変数 | ほかのスレッドから見えない | なし（文面だけで決まる） |

はじめの3つは、待っていないスレッドがある間に main が見たら止まる。`b = out` や `f(out)` のように入れ物にほかの名前が付いた後で、スレッドが書き込んでも止まる。
どれかの形から外れた使い方が1つでもあれば、ファイルを読まない。

番号の重なりは文面だけでは決まらないので、動かしながら確かめる。1つの順で動かして、2本が同じ番号を触らず、順による操作もなければ、
スレッドは互いに何も受け渡していない。だから、どの順でも各スレッドは同じ番号に同じ値を書く。

### 比べた案

| 案 | 採らなかった理由 |
| --- | --- |
| 番号の式（`i`・`i * 2`）を読んで、重ならないことを文面で示す | `while i < n; …; i += 3; end` のような、よくある分け方が読めない |
| 起こす順を決めて `ConditionVariable#wait` を進める | どの順でも同じと言うには、待つ条件と起こす側の組を調べる別の理屈が要る |

## 直した誤り

- `owned?` などを自作したクラスがあるファイルで、スレッドの中の `Mutex` の持ち主を調べ忘れ、CRuby と違う値を出すことがあった。いまは対象外で止まる
- 閉じて空になった `Queue` の `q.pop(true)` は、CRuby でも Spinel でも `ThreadError` だが、意味論は nil を返す。書き換えるファイルでは代わりのクラスで正しくした。
  書き換えずに読めるファイルでは誤りが残る。`Eval.lean` の `quePopE` の2つの条件の順を入れ替えると直り、`Eval.lean` を変える次の PR で直す

## 確かめ方

- `harness/sync_check.rb`（`make check` の `sync-check`）: 5種類の値を作り、メソッドをランダムな順と引数で呼ぶ。CRuby・Spinel・意味論で、値と例外のメッセージまで一致する
- `harness/thread_check.rb`: 上の4つの形と、それを少し崩した形を足した（`--shared` でこれだけを作る）。条件を1つずつゆるめると（番号の重なりを許す、別の名前を許す、
  並びを見せる、いくつものスレッドが書く変数を許す）、4通りとも食い違いが見つかる
- `tests/thread_order/shared_*.rb`: 判定をすり抜けそうな 20 本。どれも最後まで動かない
- `harness/source_rewrite_check.rb`: 書き換わるテスト 127 本の前後を CRuby で動かした。80 本は全部同じで、47 本は対象外で止まるなどで比べられない

## Spinel のテスト

書き換えた文面が前と変わったのは 126 本。新しく読めたのは 29 本で、一致 17 本、途中で対象外 12 本。不一致と、読めなくなったものはない。

残りの多くは、`until stop` で別のスレッドの書き込みを待つもの、2本以上が積む `Queue`、`Thread#raise`・`kill`、`sleep` で順を決めるもの、ソケットや FFI。
どれも、結果が順によるか、順によらないと文面からは言えない。
