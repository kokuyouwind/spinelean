# 組み込みのクラスを開き直す形の残りを読む（2026-12-28）

Spinel のテストで読めないもののうち、組み込みのクラスやモジュールの開き直しだけが理由のもの（114 本）を、読める形から順に読めるようにした。
読む側だけを直し、`Eval.lean` と定理の主張は変えない。残りの理由が1〜3本ずつに分かれたところで区切った。

## 決めたこと

| 形 | 読み方 |
| --- | --- |
| `String.prepend(M)`、`class Array; prepend M; end`、`K.prepend(Module.new { … })`（`CorePrependPass`） | M の def を組み込みのクラスの本体に写す。`super` は、置き換える前のメソッドの別名を呼ぶ。同じ名前をほかの所でも定義するもの、並びを尋ねる語（`ancestors` など）があるファイル、すべての値に届く Object・Kernel などは読まない |
| `included` フックや `class_eval` の中で組み込みのクラスを変える形、記号の一覧を回す `define_method` | 一覧と変える先が文面から決まれば、クラスの本体に並べる |
| MatchData の `==`・`===` の定義し直し（`CoreEqualsPass`） | 中で呼ぶ `!=`・`===`・`case` の `when` を、`==` の呼び出しに書き出す。数の `===` は、知らない値には相手の `==` を呼ぶので、その向きで書く |
| 捕まえない例外の `message` の定義し直し | 例外の表示で message が呼ばれても、標準エラー出力の文のほかに何も変わらないもの（例外の中身を読むだけの文字列）なら読む |
| 組み込みの値の `@x` を、`instance_variable_get(:@x)`・`instance_variables`・`defined?(@x)` で見る | 値ごとの表を読む関数に直す。名前が文面にないもの、`remove_instance_variable` は読まない |
| いつも凍結している値（整数など）のメソッドが読む `@x` | nil |
| 定義し直す前に、トップレベルで動く `a == b` と `f(&x)` | 組み込みのまま残す |
| 開き直したクラスの中の `to_enum` | 受け手を書かない組み込みの呼び出しだけの本体なら、`next` で回し直してもよいと判断する |
| 文字列でない値を返す `inspect` | `p` などは、返した値の `to_s` を使う |
| `==` を定義し直したクラスと、配列・Hash の `==` | 配列と Hash の `==` が組み込みのままなら、要素を前から順に、定義し直した `==` で比べる |
| `RUBY_ENGINE` を見て分ける定義、ほかの段が対象外で止める文を足したファイル | 足した文が、定義し直した名前を中で呼ばなければ読む |

効果（main と比べた数、足したテストを除く）: 読めない → 一致 26 本、対象外 → 一致 1 本、読めない → 対象外 3 本。違う値と、一致からの後退は 0 本。

## 残り

- MatchData のほかのクラス（Symbol・Rational など）の `==` と `case`、引数の数が合わない演算子の定義
- `Range#each` の undef や定義し直しと、ブロックなしの `map`・`partition`（7 本）、Complex の `fdiv`（2 本）
- Object・Kernel の `respond_to?`・`instance_variables`・`name` などの定義し直し、`class Module`・`class Class` の組み込みのメソッドの置き換え（約 10 本）
- 組み込みのクラスを開くファイルの `instance_eval`・`instance_exec`（約 5 本）、`method_missing`・`undef`（約 5 本）
- 開いた本体の条件の中の def と定数、`x = attr_writer :a`（約 6 本）、`include Comparable`（2 本）、キーワードを取るメソッドに `*xs` や `**nil` を渡す形（2 本）
- 組み込みの例外の `initialize` で `@x` に入れる形、Random の値

読めるようになったファイルから、main に前からあったキーワード引数の誤りが2つ見つかったので、一緒に直した。
書き換えを混ぜる検査が見つけた、`for`・Comparable・`$1`・`respond_to?`・Time の継承・Data のキーの誤り6種類も直した（どれも changes/ の同じ名前の記録に書いた）。

## 検査

- `harness/core_reopen_check.rb --kind rest`（`make check` の `core-reopen-check`）: 上の形のランダムなプログラムを、CRuby と意味論で比べる。
  種を変えて約7,000本を流し、違いは 0 本
- `tests/programs/` の `core_reopen_prepends.rb`・`core_reopen_match_equals.rb`・`core_reopen_ivar_names.rb`
- `tests/programs/keyword_box_core_functions.rb` と `harness/keyword_box_check.rb`
- `make changed-programs` と、種を変えた `harness/rewrite_mix_check.rb`
