# respond_to?・super・クラス自身のインスタンス変数を読む（2026-12-24）

## 決めたこと

Spinel のテストのうち「super の行き先」と「respond_to?」が理由で読めないもの（数え直して 102 本）を、`Eval.lean` を変えずに
読む前の書き換えで減らす。意味論と定理の主張は変えない。同じに動くと文面から言い切れないファイルは、そのまま残して断る。

| 元の形 | 書き換えた形 | 段 |
| --- | --- | --- |
| `x.respond_to?(m)`・`x.respond_to?(m, all)` | `__sr_responds(x, m)` など。クラスごとのメソッドの一覧で答える | `RespondPass` |
| `Foo.respond_to?(:new)` | 答えが文面で決まれば `true`・`false` | `RespondPass` |
| `def respond_to?`・`def respond_to_missing?` | 別の名前のメソッドにして、上の関数から直接呼ぶ | `RespondPass` |
| `initialize` の中の `x = super`、上に `initialize` のない `super(1)` | 呼び出しの後の値を `nil` などにした式、ArgumentError | `SuperPass` |
| トップレベルの `super` | NoMethodError を起こす式 | `SuperPass` |
| `Object.new.class`・`xs.map(&:class)`・`x.instance_of?(Object)` | 内部のクラスを `Object` に戻す関数を通す | `ObjectPass` |
| `Foo.instance_variable_get(:@x)`、`o.instance_variable_set(n, v)`（o はクラスかもしれない値） | クラスの関数にした読み書きを、クラスの名前で選ぶ | `ReflectionPass` |
| include もする `module_function` のモジュール | モジュールの関数と、include 用のメソッドの両方を作る | `ModulePass` |

### 一覧で答える理由

意味論の `respond_to?` は、引数1つで、private のないプログラムにだけ答える。可視性は読む前の書き換えが検査に直しているので、
意味論に尋ねても private のメソッドは見えてしまう。そこで、ファイルのクラスと、値になりうる組み込みのクラスについて、
public の名前とそうでない名前の一覧を作り、`o.is_a?(C)` で分けて答える。組み込みのクラスの一覧は `harness/respond_probe.rb` が
固定した CRuby から作る（`harness/respond_names.rb`）。

一覧の中の名前は逆さに書く。後の段が、文字列の中の `send` や `method` を呼び出しと取り違えて、書き換えをやめるのを防ぐため。

## 書き換えないもの

- `define_method`・`undef`・`class_eval`・`prepend`・特異メソッドなど、メソッドの一覧が文面から決まらないファイル
- `respond_to?` を定義し直し、`to_str` などの暗黙の変換も定義するクラス（変換するかどうかも変わるため）
- 組み込みのクラスを開き直しているファイル

## 効果

1つ前の変更（docs/decisions/2026-12-24-builtin-blocks.md）を入れた木と比べて、読めなかった Spinel のテスト 58 本が読めるようになった。
前から読めていて読み方が変わったものは 63 本ある。合わせた 121 本のうち、CRuby と一致するものは 20 本から 79 本に増え、
37 本は途中で対象外になり（そこまでの出力は同じ）、5 本は意味論が使えない名前を持つので断る。
読めなくなったものと、前と一致しなくなったものはない。

## 確かめ方

- `harness/respond_check.rb`（`make check` の `respond-check`、350 本）: 6種類の書き方のプログラムを作り、CRuby と意味論の出力を比べる。
  種を変えて 5,000 本ほどを流した。途中で、トップレベルの private な `def` と同じ名前の public なメソッドを見えないと答える誤りを
  見つけて直した。`reflection-check` でも、`respond_to?(:initialize, true)` に false と答える誤りを見つけて直し、この検査にも足した。
  直した後は不一致 0
- `harness/source_rewrite_check.rb` で、読み方が変わったものの書き換えの前後を CRuby で比べた。`instance_exec` に渡したブロックの
  `self.class` が内部の名前になる誤りをここで見つけ、直した。違いが残るのは `poly_object_default_render.rb` の1本で、
  `Object.new` の値をそのまま表示するもの。意味論は前から対象外で止まるので、違う出力にはならない
- `Range`・`Numeric` などの継承を読む変更（docs/decisions/2026-12-24-core-bases.md）と合わせた木で、`source_rewrite_check.rb` を
  Spinel のテスト全部に流すと、33 本で前後が違った。33 本とも最後までは読めないので、違う出力は出ていなかった。次のように直し、全部同じになった
  - 条件・メソッドの中の `def`・`attr_*`・`include`、受け手のある `extend`・`include`、文字列の `class_eval`、トップレベルの `alias` のように、
    いつ何が増えるかが文面から決まらないものがあれば、一覧で答えない（`stray?`）
  - 例外のクラスは、下のクラスから順に調べる。前は `NoMethodError` の値を `NameError` の表で答え、`respond_to?(:args)` が false になった
  - 値として渡されたモジュールにも一覧を使う。決まらないクラスと、モジュールの中の例外クラス（`Encoding::…` など）は対象外で止める
  - 組み込みのクラスにメソッドを足すライブラリを `require` するファイルと、`Enumerator` の子のクラスを使うファイルは書き換えない
  - `Object.include(M)` のあるファイルの `Object.new`、`Struct.new` で作ったクラスを開き直したファイルの `super`、
    `singleton_methods` を尋ねるファイルのクラス自身の変数は、書き換えない
- `tests/programs/` の `respond_to_tables.rb`・`super_initialize_value.rb`・`object_new_class.rb`・`class_ivar_reflection.rb`・`duck_cost.rb` で、
  CRuby・Spinel・意味論の一致を確かめた。`class_respond_to_private.rb` は Spinel だけが違う（報告候補の下書きに足した）

## 残り

102 本のうち 70 本がまだ読めない。このうち多いものは次のとおり。

- 32 本は、行き先が文面から決まらない `super`。クラスを開き直して後から `include` するもの、`Enumerable` のメソッドを上書きして `super` を呼ぶもの、
  `method`・`ancestors`・`superclass` を定義し直すものなど
- 14 本は `respond_to?`。`method_missing` で別のオブジェクトに渡すクラスが `@o.respond_to?(m, all)` で答える形が多い
- 4 本は `BasicObject.new`（Spinel のテスト全体では 17 本）

これとは別に、`initialize_copy` を定義するテストが 35 本ある。意味論がこの名前を使えないので断っていて、`dup`・`clone` の読み替えが要る。
