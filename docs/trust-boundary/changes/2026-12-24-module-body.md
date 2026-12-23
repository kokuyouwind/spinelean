# モジュールの本体の文・`Object.new`・`Regexp.new`（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-module-body.md](../../decisions/2026-12-24-module-body.md)。

## 補題と定理

`lean/SpinelSem/Specs/LevelNames.lean`（`tests/programs/level_names.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）。
`Names h b a xs` は、モジュールの表 `@names` の中身が配列 `xs` であること:

- `register_call`: `register(name)` は `@names` の末尾に `name` を足し、前に登録した数を返す。ほかの配列・オブジェクト、変数、出力は変えない。
  前提は、Spinel モードで登録した数が int64 に収まること
- `name_of_call`: `name_of(level)` は `@names` の `level` 番目を返し（範囲の外なら nil）、何も変えない
- `register_then_name_of`: `register(name)` が返した番号を `name_of` に渡すと `name` が返る
- `body_call`: 本体に書いた `register(:low)`・`register(:mid)`（読んだ後は関数 `__sr_2`）を動かすと、`@names` の末尾に `:low`・`:mid` がこの順に足される
- `program_output`: ファイル全体の出力

補助の補題は `Names.set`・`constGet_set_arr`。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、モジュールの本体の文、クラス・モジュールの本体のローカル変数、`private_constant`、モジュールの `attr_accessor`、
クラスの名前を見せる `Object.new`、`Regexp.new`、式展開のある正規表現、`Regexp.escape`・`union`・`last_match` に広がった。

読む範囲を狭めたのは1つ。本体の定数の式が、後ろに書いた関数を、ほかの関数を通して呼ぶ形は読まない（CRuby では NoMethodError なのに、意味論は値を返していた）。

## 信頼する基盤

`harness/source_rewrite_bodies.rb`・`harness/source_rewrite_values.rb`・`harness/ast_regexp.rb` が、Ruby ソースから意味論の AST への変換に加わる。
ここに誤りがあると、元と違うプログラムについての証明になる。

- モジュールの本体の文を、モジュールの定義の後に動かしても同じであることの判定（`ModuleBodyPass#commutes?`）
- `Object.new` のクラスの名前を `Object` に戻すところに漏れがないこと（`ShownNames`。`NamespacePass` と共通）
- `Regexp.escape`・`Regexp.union` を Ruby で書いた定義（`RegexpPass`）が CRuby と同じ文字列を作ること
- `Regexp.new` と式展開のある正規表現を、リテラルと同じ `%regexp` にすること。実行時にできた文字列が正しくない正規表現なら、RegexpError ではなく
  意味論の対象外で止まる
