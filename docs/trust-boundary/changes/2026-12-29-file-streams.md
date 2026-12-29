# ファイル・標準入出力・プロセスの値の残りを読む（2026-12-29）

決定の記録は [docs/decisions/2026-12-29-file-streams.md](../../decisions/2026-12-29-file-streams.md)。

## 補題と定理

足していない。`Specs/CloseOnError.lean`・`NewestBackup.lean`・`PrivateKeyFile.lean` の対象の AST（`FromRuby/`）は、代わりのクラスの文面が
変わったので作り直した。定理と証明はそのまま通る。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換えと、代わりのクラス（`harness/`）。前後が CRuby で同じに動くことを信頼する。定理に出てこない前提が増えた。

- **自分のソース**: `__FILE__` を開くプログラムは、spinelean が読んだときと同じ中身のファイルで起動し、動く間にほかから変わらない。
  読める権限がある
- **片づけてから使う名前**: `File.delete(x) if File.exist?(x)` の x がはじめからあれば、消せるふつうのファイルである。
  `Dir.mkdir(x) unless Dir.exist?(x)` の x がはじめからあれば、中に書けるディレクトリである。その中身を尋ねれば、対象外で止まる
- **番号と時間**: 開いたファイルの番号（`fileno`）、`Process.pid`・`Process.ppid`、`Process.times`・`Process.clock_getres` は、時計と同じ列から
  読む。列を1つ決めた定理は、その値だったときのことだけを言う。プロセス番号は動く間に変わらない
- **表**: `File::Constants`・`Process` の定数、Signal の名前と番号、IO の例外の文は、Linux の CRuby 4.0.4 で測ったもの
- **標準出力**: `$stdout` と `$stderr` への書き込みは失敗しない（`tty?` のように、つながっている先で変わることは対象外で止まる）

確かめているのは `harness/file_form_check.rb`（新しい）・`harness/clock_value_check.rb`（形を足した）・`harness/file_check.rb`・
`harness/stream_check.rb`・`harness/directory_check.rb`・`harness/file_stat_check.rb`・`harness/socket_check.rb`・`harness/changed_programs.rb`・
`harness/rewrite_mix_check.rb`。
