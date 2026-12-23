# クラスの値の new・比較と、フックを実際に呼ぶこと（2026-12-23）

ユーザーの方針（「実装範囲はおすすめで進めてよい」2026-12-02）に沿って、クラスを値として使う形の残り（`x.class.new`、クラスどうしの `<`）と、
それまで読まずに断っていたフック（`self.included`・`self.inherited` など）を扱う。基準は CRuby 4.0.4 と Spinel 3e1072e301。

## 調べたこと

Spinel のテスト 16921 本のうち、フックを定義するものは `included` 242 本、`extended` 59 本、`inherited` 53 本、`method_added` 38 本。フックの中身は
`base.extend(ClassMethods)`、`puts "..."`、`base.class_eval do ... end`、`LIST << sub` が多い。フックは「include の後」「クラスを開いた直後、本体より前」
のように定義の途中で動き、その時点までに定義したメソッドだけが見える。

## 決めたこと

### クラスの本体の途中で動くコード

意味論のクラスの定義は、メンバーを全部まとめて1度に登録する。途中で動くコードを扱うために、本体を**動くコードの前で区切る**。

```ruby
class C < P          # class C < P（メンバーなし）
                     # P.inherited(C)
  def f = 1          # class C < P: f（again）
  puts new.f         # puts C.new.f
  def g = 2          # class C < P: f, g（again）
end
```

- 区切りごとの定義は、はじめからそこまでのメンバーを**全部**持つ。2つ目からは `ClassDef.again` を立て、`ClassDef.registerAgain` が
  メソッドの表の先頭に足す（後の定義が優先される）。増えた分だけを持たせる案は、`mutable`（オブジェクトをヒープに置くか）や既定の
  コンストラクタの決め方が区切りごとに変わるのでやめた
- 途中で動くコードのないクラスは、前と同じ1つの定義になる。既存のプログラムの生成物は変わらない
- `ClassDef.ok` は、`again` の定義について、同じ名前のクラスがすでにあり、モジュール・Struct でないことを確かめる
- オブジェクトをヒープに置くかは区切りによらず同じにする（どれかで置くなら、どの区切りにも印の writer `%frozen` を足す）

評価器にフックの呼び出しを組み込む案（`register` が `inherited` を呼ぶ）もあったが、定義の登録が評価を呼ぶ相互再帰になり、クラスを定義するすべての
プログラムの証明に影響するのでやめた。フックの呼び出しはふつうの式 `P.inherited(C)` として生成物に現れるので、証明でもふつうの呼び出しとして扱える。

### フックの呼び方

- `inherited`: 上のクラスの関数の表に `inherited` があれば、クラスを開いた直後に呼ぶ
- `method_added`・`singleton_method_added`: その時点の関数の表にあれば、`def`・`attr_*` のたびに呼ぶ（`attr_accessor :x` は `:x` と `:x=` の2回）
- `included`・`extended`: `include M`・`extend M` のすぐ後に呼ぶ。中の `base.extend(K)`・`base.include(K)`・`base.attr_*`・
  `base.class_eval do ... end` は、そのクラスの本体に書いたのと同じ文に置き換え、前後の文は `M.__included1` のような関数に分ける。
  分けた文にローカル変数や `return` がまたがるときは読まない
- フックの中の最後の `super`（`Class#inherited` など）は何もせず nil
- `prepended`・`append_features`・`const_missing` などは、前と同じく読まない

### クラスの関数の継承と self

- 上のクラスの関数と `extend` したモジュールのメソッドは、下のクラスの関数 `D.f` として読み直して写す。中の self は D に決まる。`super` は同じ self で
  次の関数（`D.__super1_f`）を呼ぶ。写すのは、呼ばれる可能性のある名前だけ
- クラス自身の `@x` は、クラスごとの隠れた定数のセル `$@C@x` に入れる（グローバル変数と同じ形）
- 値のクラスの関数の呼び出し `k.f(...)` は、クラスの名前から `C.f` を引く
- モジュールは値にしない。`"#{self}"` と `self.name` だけを名前の文字列に読む

### クラスの値

- `k.new(...)` は `nil.%conv("%class_new", k, ...)` に読み、このファイルのクラスなら `C.new(...)` と同じ initialize を呼ぶ（`classNewUser?`）。組み込みの
  クラスは、引数なしの Array・Hash・String と例外クラスを作る。Integer などは NoMethodError、ほかは意味論の対象外
- `<`・`<=`・`>`・`>=`・`<=>`・`superclass`・`include?` は `classCmpE`・`classSuperE`。祖先は `classUps`（`Object`・`BasicObject`・`Numeric`・`Time` は、
  `is_a?` のための `classAncestors` では足りないので書き足した）。値にできるクラスの全組と Comparable・Enumerable・Kernel との組で CRuby と一致する
- 両辺ともクラスだと文面からわからない `a <=> b` は、意味論の対象外のまま

### 読む前の書き換え

モジュールの中のモジュール（`module M; module ClassMethods`）は、フックがあっても外に出す（`NamespacePass`）。フックに渡るクラスの名前が変わらないように、
外に出すものがモジュールだけのときに限る。2つに分かれたモジュールをまとめる `ReopenPass` は、間がフックを動かさない定義だけなら動く。

## 結果

- Spinel のテスト 16921 本で、一致が 124 本増えた。一致から外れたものはない
- 見つけた Spinel の誤りは2件: クラスの関数の super の先で self が上のクラスになる（tests/programs/class_super_self_spinel_bugs.rb）、`Object` と
  モジュールの比較が nil にならない（tests/programs/class_compare_object_spinel_bugs.rb）

## 残り

- `A.extend(M)`・`k.class_eval` をクラスの本体や included・extended の外で呼ぶ形、`prepend`、クラスの関数の `&blk`、Struct・Data に include したときのフック
- 同じ本体の中で同じ名前の `def self.f` を2度書く形
