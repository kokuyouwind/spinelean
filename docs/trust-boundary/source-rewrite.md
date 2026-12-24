# 読む前の文面の書き換え（2026-12-24 まで）

[信頼の境界](../trust-boundary.md) の、`harness/source_rewrite.rb` についての長い2行をここに移して閉じた
（docs/decisions/2026-12-24-conflict-free-layout-2.md）。以後の書き換えの記録は [changes/](changes/) に1変更1ファイルで書く。

## 書き換えるもの

- キーワード引数
- 演算子の定義
- `require` するライブラリ
- モジュールの中のクラスや `include`
- 組み込みのクラスを開く形・継承する形
- 呼び出しの `*xs`
- 添字への多重代入
- `Hash.new` のブロック
- ブロックと proc の必須でない引数・キーワード引数
- 組み込みのメソッドに渡すキーワード引数
- `Enumerator.new` のブロック
- Method の値
- `to_enum`・`enum_for`
- モジュールの本体の文
- `Object.new` など

## 信頼する基盤としての説明

- strscan・ostruct・json・monitor の `require` は、`harness/library_sources/` に Ruby で書いた定義に置き換える。
- モジュールの中のクラス `M::C` は、トップレベルのクラス `M__sr_C` にする。
- 組み込みのクラスを開いて足したメソッドは、受け手を引数にとる関数 `__sr_Array_f(x)` と、値のクラスで呼び分ける関数にする。
- `class S < Array` の値は、組み込みの配列を作り、S の値だったことをグローバル変数の表に覚える。
- モジュールの本体に書いた文は関数 `__sr_1` などにして、モジュールの定義の後に書いた順に呼ぶ。
- 後ろの定義が文から見えるかもしれなければ読まない。

`ARGV`・標準入力・`ENV` の読み方と、定理の前提は、[信頼の境界](../trust-boundary.md) の「信頼する基盤」に書く。

## 検査

- 2026-12-24 に 6,210 本を動かし、結果が毎回変わる・意味論の対象外で止まるなどで比べられない 295 本を除いて全部同じだった。
- モジュールの入れ子・組み込みのクラス・`*xs`・組み込みのメソッドの呼び出し・ブロックと proc の引数などの書き換えは、`namespace-check`・`core-class-check`・`splat-check`・`helper-check`・`builtin-keyword-check`・`proc-check` がランダムなプログラムでも比べる。
- モジュールの本体の文は、`harness/ast.rb` がモジュールの定義の後に動かすので、`body-check` が CRuby と意味論を比べる。
- `generator-check` は、`Enumerator.new` と `to_enum`・`enum_for` を書き換えて読んだ意味論の出力を、元のプログラムを動かした CRuby と比べる。
- `harness/source_rewrite_check.rb` は、ライブラリの定義にないメソッドの表が CRuby の実物と合うかも確かめる。

## 決定の記録

- docs/decisions/2026-12-23-source-rewrite.md
- docs/decisions/2026-12-23-library-rewrite.md
- docs/decisions/2026-12-23-module-rewrite.md
- docs/decisions/2026-12-23-core-class-rewrite.md
- docs/decisions/2026-12-23-splat-arguments.md
- docs/decisions/2026-12-24-proc-parameters.md
- docs/decisions/2026-12-24-proc-keywords.md
- docs/decisions/2026-12-24-helper-methods.md
- docs/decisions/2026-12-24-builtin-keywords.md
- docs/decisions/2026-12-24-own-method-keywords.md
- docs/decisions/2026-12-24-core-class-stages.md
- docs/decisions/2026-12-24-enumerator-new.md
- docs/decisions/2026-12-24-instance-exec.md
- docs/decisions/2026-12-24-to-enum.md
- docs/decisions/2026-12-24-module-body.md
