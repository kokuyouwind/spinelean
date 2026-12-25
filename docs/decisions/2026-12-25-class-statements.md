# クラス変数と、式やループの中の class・def を読む（2026-12-25）

## 決めたこと

4番目のまとめの木で、CRuby の bootstraptest と Spinel のテストの読めないものを数え直した。クラス変数だけが理由のものが Spinel のテストに
約 55 本、class・def の本体に関わるものなど形の近いものが bootstraptest に約 75 件あった。これを書き換えで読む。`Eval.lean` は変えない。

| 書き方 | 読み方 | ファイル（`harness/`） |
| --- | --- | --- |
| `@@x` の読み書き・`\|\|=`・`&&=`・多重代入・`defined?(@@x)`・`class_variable_get`・`class_variable_set`・`class_variable_defined?` | グローバル変数 | `source_rewrite_class_variables.rb` |
| 式・繰り返し・class の本体の中の `class C; 文…; end`、`class << C; 式; end` | クラスを作る文と、本体の文に分ける | `source_rewrite_class_statements.rb` |
| `rescue` の中の、class と module の食い違い・親クラスの食い違い | `raise(TypeError, …)` | 同じ |
| `def self.const_missing` | ない定数を読むところを、その呼び出しにする | `source_rewrite_const_missing.rb` |
| `binding` と、文面の決まった `eval("…", b)`・`b.eval("…")` | 文面を番号で選んで動かす lambda | `source_rewrite_bindings.rb` |
| `alias :"m#{"3"}" m1`・`7::C = 1`・`Object::X \|\|= v`・`# frozen_string_literal: true` のファイルの `"a".frozen?`・`print $~` など | 文面から決まる値か、同じに動く書き方 | `source_rewrite_literal_forms.rb` |
| 式展開の `"#@x"`・`"#$x"` | `"#{@x}"` と同じ | `ast.rb` |
| 値を使わない `proc(&b)`・`Proc.new(&b)` | ブロックがあるかを見て、なければ例外にする | `source_rewrite_same_forms.rb` |

### クラス変数の決め方

- 継承と include でつながったクラスは同じ変数を使う。つながりのないクラスの同じ名前は、別の変数にする
- 読む前に必ず値が入ると文面から言えないときは、値を入れたことを覚える変数を足す。値が入る前に読むと `NameError` になる
- 1つのクラスの中だけで使い、本体のはじめに書いた値を入れるものは、前からの読み方のまま。生成物は変わらない

### class の本体の文の決め方

- 本体の文がクラスの中でも外でも同じに動くなら、外に並べる。`break` と `next` もそのまま、外の繰り返しを抜ける
- `self`・`@x`・`@@x`・局所変数を使うなら、クラスのメソッドにしてその場で呼ぶ

## 直した誤り

- トップレベルの proc の中の `return` は、lambda のあるファイルでは読まない。CRuby は、lambda の中から呼ばれたときに `LocalJumpError` にする。
  前は、そのままプログラムを終えていた
- `harness/coverage.rb` は、bootstraptest の `frozen_string_literal:` の指定を落としていた。指定を付けて数え、起動の引数で全体の扱いを変える
  8件は数えない（1,694 件が 1,686 件になる）

## 読まないもの

- `class_variables`・`remove_class_variable`、名前が実行時に決まる `class_variable_get`。クラスの `freeze`・`dup`・`clone` があるファイル
- 値が必ず入るとは言えないクラス変数を、`for` の変数にする形
- 2か所以上の `binding`、文面が実行時に決まる `eval`

## 結果

4番目のまとめの木（`db528318`）と比べた。

- Spinel のテスト: 一致が 53 本増えた。最後まで比べられず途中で意味論の対象外になるものが 6 本増えた。読めなくなったものと、違う値は 0
- CRuby の bootstraptest: 1,686 件のうち、一致が 1,248 件から 1,315 件に、意味論の対象外が 52 件から 35 件に、読めないものが 388 件から 330 件に
  なった。違う値は 0。前の数は、数え方を直す前の 1,694 件のもの
- 前から読めていた Spinel のテスト約 10,000 本のうち、読み方が変わったのは 5 本。リテラルの `frozen?` と `$~` の形で、違う値はない
- クラス変数・ループの中の class などの誤りやすい形を約 220 本、手で書いて CRuby と比べた。違いは 0
- `harness/class_statement_check.rb` を種を変えて 1,900 本流し、CRuby との違いは 0。読めないものは約 2 割
