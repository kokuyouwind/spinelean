# ファイル・パイプ・ディレクトリを読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-program-files.md](../../decisions/2026-12-25-program-files.md)。

## 補題と定理

`lean/SpinelSem/Specs/CloseOnError.lean`（`tests/programs/close_on_error.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `write_log_run`: `write_log("app.log", fails)` は、`File.open` のブロックの中で例外が起きても起きなくても、ファイルを閉じる。
  中身は、例外が起きたら `"start\n"`、起きなければ `"start\ndone\n"`。両モード。
- `write_log_quiet`: 出力はしない。
- `ready_ok`: 上の2つが始まる状態は、トップレベルを `write_log` の定義まで例外なく動かした状態。
- `program_output`: ファイル全体の出力。

前提は、名前が `"app.log"` であることと、呼び出しの深さとくり返しの上限が 30 以上であること。定理が述べているのは、書き換えた後の
プログラムについて。本物のファイルと同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、このプログラムが作ったファイル・フォルダ・パイプの読み書きと、パスの計算、`Errno` の例外に広がった。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、次が加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- `harness/library_sources/files.rb`: 代わりのクラス `File`・`IO`・`Dir`。先読みと書き出しのタイミング、例外の文、対象外で止める条件
- `harness/source_rewrite_files.rb`: 書き換えてはいけない形を見つけること、プロセス番号と一時フォルダの名前が結果に出ないと判定すること、使うメソッドだけを置くこと
- `harness/source_rewrite_errno.rb`: `Errno` の例外のクラス・文・番号
- `harness/ast.rb` の `library_class?`: 中身のない `class SystemCallError < StandardError; end` を読むこと

ファイルを使うプログラムの定理は、次の前提の上で、元のプログラムについての定理になる。どれも Lean の主張には出てこない。

1. 書き込み・作成・名前の変更は失敗しない（親のフォルダ、権限、空き容量）。空にして作る開き方と `Dir.mkdir` は、はじめて出てくる名前なら成功する
2. ほかのプログラムが、同じファイル・フォルダ・パイプを触らない
3. 書き方をそろえた後で違う名前は、違うファイルを指す（リンク、大文字と小文字を区別しないディスク、作業フォルダの中を指す絶対パスを考えない）
4. プロセス番号と一時フォルダの名前は、ほかの名前とぶつからない
5. 例外の文と番号、先読みの大きさ、開くときの数のフラグは、Linux の CRuby 4.0.4 のもの
6. 渡した権限と umask は、結果に出ない

書く前のファイルがあるかどうかで結果が変わる形は、前提にせず、意味論の対象外で止める。

確かめているのは `harness/file_check.rb`（毎回、新しい空のフォルダで動かす）と `harness/source_rewrite_check.rb`。
