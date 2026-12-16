# オブジェクトのキー・respond_to?・__send__・defined?(@x)・モジュールのインスタンス変数（2026-12-16）

docs/roadmap.md の実証の候補「Observable」（Spinel `packages/observer`、ruby/observer 0.1.2）を、手を加えずに読むための下調べと、
その最初の一歩。`observer.rb` と、Spinel のテスト `test/observer_changed.rb` を `bin/spinelean check` にかけると、次のものが読めなかった。

| 足りないもの | `observer.rb` での使いどころ | この変更 |
| --- | --- | --- |
| モジュールのメソッドの中のインスタンス変数への代入 | `@observer_peers = {}`・`@observer_state = state` | 入れた |
| `defined?(@x)` | `unless defined? @observer_peers` | 入れた |
| ユーザーのクラスのオブジェクトを Hash のキーにする | `@observer_peers[observer] = func`・`delete observer` | ヒープに置いたオブジェクトだけ入れた |
| `respond_to?(m)` | `observer.respond_to? func` | 入れた |
| `__send__(m, ...)` | `k.__send__(v, *arg)` | 引数を並べて書く形だけ入れた |
| 可変長引数 `*arg` と、呼び出しの `*arg` | `notify_observers(*arg)` | 次の段階 |
| 代入のメソッドの `def`（`def price=(value)`） | テストの `Stock#price=` | 次の段階 |

## 意味論（Eval.lean）

- **モジュールのインスタンス変数**: `ClassMember.moduleOk` が代入を断らなくなった。include したモジュールのメソッドが代入するクラス
  （`ClassDef.inclMutates`）は、クラスの本体が代入しなくてもヒープに置く（`inclToMethods`・継承したクラスの `methodsIn`）。
  Struct・Data のクラスには include させない（`includesOk`。メンバーはインスタンス変数でなく、Data は凍結している）。
  前は断っていた形だけが変わるので、読めていたプログラムの意味は変わらない
- **`respond_to?`・`__send__`・`send`・`defined?(@x)`**: `objIntrospect`。メソッド表に `C#f` がなかったとき（`invokeO` の最後）に、
  受け手が Struct・Data でないユーザーのクラスのオブジェクトなら見る。`respond_to?`・`__send__`・`send` はクラスに定義できない名前
  （`reservedMethodNames`）なので、ユーザーのメソッドと食い違わない
  - `respond_to?(m)`: 表に `C#m` があれば true（継承・include したメソッドも `C#m` の名前で表にある）。initialize は private なので false。
    表にない名前は、Object が持つ名前（`topReservedNames`）・識別子でない名前（`==` など）・Comparable か Enumerable を include した
    クラスなら意味論の対象外、ほかは false（トップレベルの `def` は Object の private メソッドなので false でよい）
  - `__send__(m, ...)`・`send(m, ...)`: 表の `C#m` を受け手と残りの引数で呼ぶ。表になければ対象外（Object のメソッドかもしれない）
  - `defined?(@x)`: `harness/ast.rb` が `self.%ivar_defined("@x")` に読む。インスタンス変数の表に `@x` があれば `"instance-variable"`、
    なければ nil。値オブジェクトの initialize の中は `self` が対象外なので、そこでは書けない
- **オブジェクトのキー**: `hashObjKeyO`。ユーザーのクラスは `hash`・`eql?` を定義できないので、キーは Object#hash・Object#eql? の
  同一性で比べる。ヒープに置いたオブジェクト（`.ref C b`）は番地が同一性なので、組の列の中で値として等しいキーがちょうど同じ
  オブジェクト。`[]`・`[]=`・`key?` の仲間・`fetch`・`delete` を受ける。値オブジェクト（`.obj`）は同一性を持たないので対象外のまま
  （中身の同じ2つのオブジェクトを、CRuby は別のキーにする）。Struct・Data は `hash` がメンバーで決まるので入れない

## 読み取り（harness/ast.rb）

- `defined?(e)` は e がインスタンス変数のときだけ読む（括弧は外す）
- `respond_to?`・`__send__`・`send` はレシーバつきの呼び出しとして読む（`INTROSPECT_SENDS`）。ブロックつきは読まない。
  `private` を書いたプログラムの `respond_to?` は読まない（private のメソッドに false を返すのを意味論が区別しない）
- モジュールのメソッドの中のインスタンス変数への代入を読む（モジュールの関数 `def self.f` の中は今までどおり読まない）

## 残したもの

- 値オブジェクトのキー。`observer_changed.rb` の `Log` は initialize の外で代入しないので値オブジェクトになり、キーにできない。
  オブジェクトの同一性を値オブジェクトにも持たせるのは意味論の根っこの変更なので、Observable を写すときは観測する側のクラスを
  ヒープに置く形（`attr_accessor` を持つなど）で書く
- `public_send`（private のメソッドを呼ばない）・`respond_to?(m, true)`・`__send__` にブロックを渡す形
- Hash リテラルのキーのオブジェクト（`{obj => 1}`）・`store`・`Set` の要素のオブジェクト

## Spinel

`tests/programs/object_introspect.rb` は CRuby と Spinel の出力が一致する（Spinel 固定版で確認）。
