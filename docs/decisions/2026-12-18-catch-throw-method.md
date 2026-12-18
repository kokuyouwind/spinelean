# catch・throw と method(:name) に対応する（2026-12-18）

ユーザーの方針（対応範囲を広げるスレッドは `docs/coverage/features.md` の「未」「一部」から選ぶ）と、
「実装範囲はおすすめで進めてよい」（2026-12-02）に沿って、Kernel の `catch`・`throw` と、
`method(:name)` が返す Method オブジェクトを意味論に入れた。基準は CRuby 4.0.4。
Value・HeapObj・Expr に構成子は足していない。評価の規則（`eval`）も変えていない。

## catch・throw の持ち方

`throw` は例外の仕組み（`.exc` の値）を借りて、ふつうの `rescue` では捕まらない隠れたクラス名 `"%throw"` の値として投げる。

- `catch(tag) { ... }` は表のメソッド `%catch`（`catchM`）。隠れた定数 `$%catch`（タグの Array。`$` の変数と同じく、
  トップレベルの最初の文の前に `harness/ast.rb` が作る）にタグを積み、ブロックを `yield [tag]` で呼ぶ。
  `rescue %throw => e` で受けたら `e.%catch(tag)`: タグが同じならその値で抜け、違えばそのまま投げ直す。`ensure` でタグを降ろす
- `throw tag, v = nil` は表のメソッド `%throw`（`throwM`）。`$%catch` にタグがあれば `%throw` を投げ、なければ
  `UncaughtThrowError`（`ArgumentError` の下。`excParent`）を `uncaught throw :tag` のメッセージで投げる（`evalSendMore` の `%throw_raise`）
- `%throw` はどの `rescue` の節（`rescue Exception` も）のクラスにも当たらない（`classAncestorsH` に `Exception` の祖先がない）ので、
  途中の `rescue` は通り抜け、`ensure` は動く。CRuby の throw と同じ
- タグは Symbol だけ。Symbol でないタグは意味論の対象外（CRuby は `equal?` で比べるので、オブジェクトの同一性を持たない値では写せない）

## Method の持ち方

`method(:f)` は `harness/ast.rb` が `Method.new(lambda, :f)` に読む。lambda は `f` と同じ必須の引数を取り、`f` をそのまま呼ぶ
（クラスの中では `self.f`、トップレベルでは `f`）。`Method` は表のクラス（`methodObjMethods`）で、`@proc` と `@name` を持つ。

- `call`・`[]`・`===`・`.()` は `@proc.call(引数...)`（8個まで。引数の数が合わなければ lambda と同じ ArgumentError）
- `to_proc` は `@proc`（`lambda?` は true）。`&method(:f)` は `harness/ast.rb` が lambda をそのまま渡す
- `arity`・`parameters` は `@proc` のもの、`name` は `@name`
- `is_a?(Method)` は true、`is_a?(Proc)` は false（`builtinClassNames`・`reservedClassNames` に `Method`）

## 意味論の対象外

- オプション引数・可変長引数・キーワード引数・ブロック引数を持つメソッドの `method`、同じ名前で引数の違う定義が複数あるメソッド、
  Symbol のリテラルでない `method(name)`、レシーバつきの `obj.method(:f)`（読まない）
- Method の `p`・`inspect`・`==`・`owner`・`receiver`・`unbind`・`source_location`・`curry`・`>>`・`<<`
- Symbol でないタグの `catch`・`throw`、引数なしの `catch`（新しい Object をタグにする）

## Spinel との差（下書き。束 T65）

- `catch` のブロックの中の `break` が LocalJumpError（reports/2026-12-18-catch-block-break.md）
- 値として使った `throw`（三項演算子の枝など）が C のコンパイルエラー（reports/2026-12-18-throw-as-value.md）
- `catch` のブロックから `return` で抜けるとタグが残り、あとの受け手のない `throw` のメッセージが空になる（reports/2026-12-18-catch-return-stale-tag.md）

テストプログラム tests/programs/catch_throw.rb・method_object.rb と `catch_*_spinel_bugs.rb`。
