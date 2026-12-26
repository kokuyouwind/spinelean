# 値として使う require と、date のライブラリ、配列の中の `*` を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-require-date.md](../../decisions/2026-12-25-require-date.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。値として使う `require`・条件の中の `require`・ない名前の `require`、`require "date"` の `Date`（日の単位だけ）、
`[*"a".."e"]`・`[*xs.each_slice(2)]`・`Hash[*xs]`・`singleton_class.attr_accessor(…)` を、書き換えて読めるようになった。

## 信頼する基盤

- `harness/source_rewrite_requires.rb`: CRuby が起動のときに読み込むライブラリと、ライブラリが一緒に読み込むライブラリの表が正しいこと。
  ないと決めた名前のファイルが、プログラムを動かす環境にもないこと（読むときの CRuby の `$LOAD_PATH` と gem で調べる）
- `harness/library_sources/date.rb`: `Date` の値・例外の文・表示が、CRuby 4.0.4 の date と同じこと
- `harness/source_rewrite_libraries.rb`: 使うメソッドだけを入れたとき、抜けたメソッドが呼ばれないこと
- `harness/source_rewrite_splat_forms.rb`: `*x` と `*x.to_a` が同じ並びになること
- `harness/source_rewrite_range_values.rb`: 後から定義するクラスの値を、クラスの名前で見分けられること

確かめているのは `harness/library_check.rb`（`make check` の `library-check`）、`harness/splat_super_check.rb`（`splat-super-check`）、
`harness/range_value_check.rb`、`harness/source_rewrite_check.rb`。

名前が決まった文字列の配列を `*NAMES` に展開するのは、文字列を書き換える呼び出しがファイルにないときだけ。Date を継承するファイルは読まない。
