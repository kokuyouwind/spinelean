# 同期のクラスと、いくつものスレッドが書き込む入れ物を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-sync-classes.md](../../decisions/2026-12-25-sync-classes.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が次に広がった。

- `SizedQueue`・`ConditionVariable`・`Monitor`・`MonitorMixin`、`Queue` の `timeout:`、`Mutex#sleep`。ほかのスレッドを待つところは、意味論の対象外で止まる
- 独立なスレッドが、番号ごとに1本だけが書く配列、同じ `Mutex` の中で足す Hash・配列の値、同じ `Mutex` の中で集めて並びを見ない配列、1本だけが読み書きする外の変数を使うもの

## 信頼する基盤

次が加わる。

- `harness/library_sources/sync.rb`: 代わりのクラスの動きと例外のメッセージ。前の `library_sources/monitor.rb` は消した
- `harness/source_rewrite_sync.rb`: どの定数と呼び出しを代わりのクラスに向けるか。時間を決めた待ちは、起こすスレッドがないので時間切れになると決めていること
- `harness/source_rewrite_thread_shared.rb`: 入れ物の使い方が、順によらない形のどれかだという判定。番号の重なりは動かしながら確かめる。
  1つの順で動かして重ならなければ、どの順でも重ならないと言えるのは、スレッドがほかの受け渡しをしないため。**この理屈は Lean で示していない**
- `harness/ast.rb`: 書き換えが置いた `module MonitorMixin` を、組み込みの名前でも読む

確かめているのは `harness/sync_check.rb`・`harness/thread_check.rb`・`harness/source_rewrite_check.rb` と `tests/thread_order/`。
