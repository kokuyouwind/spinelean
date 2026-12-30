# ファイル・スレッドと、引数・ブロック・列挙の書き換えをやめる条件をさらに狭める（2026-12-30）

決定の記録は [docs/decisions/2026-12-30-file-thread-block-stops.md](../../decisions/2026-12-30-file-thread-block-stops.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換え（`harness/`）。前後が CRuby で同じに動くことを信頼する。足した段はない。判定のうち、次が増えた。

- `source_rewrite_awaited_threads.rb`（新しいファイル。`source_rewrite_threads.rb` から分けた）・`source_rewrite_files.rb`: 作った文ですぐに待つスレッドだけなら、
  ファイルを読み書きする順は1つに決まること
- `source_rewrite_added_methods.rb`（新しいファイル）・`source_rewrite_threads.rb`・`source_rewrite_fibers.rb`・`source_rewrite_sockets.rb`・
  `source_rewrite_io_buffer.rb`: 組み込みのクラスに足したメソッドは、名前が本物・代わりのクラス・書き換えの中のどれとも違えば、元からあるメソッドの動きを変えないこと
- `source_rewrite_sockets.rb`・`source_rewrite_sync.rb`・`source_rewrite_namespaces.rb`: ほかのモジュールの中に作った同じ名前のクラスは、組み込みのクラスとは別の定数であること
- `source_rewrite_fibers.rb`: だれも投げない `catch` は、ブロックを1回動かした値になること
- `source_rewrite_files.rb`: `Dir.chdir` に渡したブロックが受け取るのはフォルダの名前であること、受け手のない `open` がないファイルの `def open` は Kernel#open と混ざらないこと
- `source_rewrite_errno.rb`: システムコールの例外クラスを値で渡しても、文は `new` に渡した値だけで決まること
- `source_rewrite_enum_for.rb`: 外から進めない Enumerator の本体は、回すたびに初めから1回ずつ動くこと。開き直した組み込みのクラスの中の `to_enum(:times)` は、
  ブロックなしの `times` と同じであること（大きさを聞くファイルを除く）
- `source_rewrite_visibility.rb`: `public_send` の可視性の調べは、ブロックがあってもなくても同じであること

main に前からあった違う値を2種類直した（決定の記録の「決めたこと」の後）。

確かめているのは `harness/thread_file_stop_check.rb`・`harness/thread_check.rb`・`harness/changed_programs.rb`・`harness/rewrite_mix_check.rb`。
