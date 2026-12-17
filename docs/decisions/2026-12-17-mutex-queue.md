# Mutex・Queue に対応する（2026-12-17）

StringIO（docs/decisions/2026-12-17-stringio.md）と同じスレッドで、`docs/coverage/features.md` で 0% だった Mutex と Queue を
意味論に入れた。意味論は Thread を持たないので、スレッドが1本だけのプログラムの挙動を写す。基準は CRuby 4.0.4（thread_sync.c）。

## 持ち方

Set・StringIO と同じく、ヒープの `.fields` のオブジェクトで、メソッドは意味論の式（`mutexMethods`・`queueMethods`）。
クラスの名前は CRuby と同じ `Thread::Mutex`・`Thread::Queue`（`harness/ast.rb` が `Mutex.new`・`Queue.new` をこの名前の new に読む）。

- Mutex: `@locked`。`lock`（ロックしていれば ThreadError `deadlock; recursive locking`）・`unlock`（していなければ ThreadError）・
  `try_lock`・`locked?`・`owned?`（スレッドが1本なので `locked?` と同じ）・`synchronize { }`（どう抜けてもロックを外す）
- Queue: 要素の配列 `@items` と `@closed`。`Queue.new`・`Queue.new(配列)`・`push`・`<<`・`enq`（閉じていれば ClosedQueueError）・
  `pop`・`shift`・`deq`（空なら、閉じていれば nil、`non_block` が真なら ThreadError `queue empty`）・`size`・`length`・`empty?`・
  `clear`・`close`・`closed?`・`num_waiting`（いつも 0）
- 例外クラス ThreadError（StandardError の下）と ClosedQueueError（StopIteration の下）を `excParent` に足した

## 意味論の対象外

ほかのスレッドを待つ操作（空で開いている Queue の `pop`。CRuby は `No live threads left. Deadlock?` の fatal）、
`synchronize` のブロックの中でロックを外す形、`pop(timeout:)`、SizedQueue、ConditionVariable、`Queue.new` の配列でない引数、
`is_a?(Mutex)`・`inspect`。

## Spinel との差

`Queue.new([1, 2])` の要素が入らない（reports/2026-12-17-queue-new-initial-items.md。束 T64）。ほかは一致した。
テストプログラム tests/programs/mutex_queue.rb・queue_new_array_spinel_bugs.rb。
