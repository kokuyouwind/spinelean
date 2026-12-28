# クラスとモジュールの本体をさらに読む（2026-12-28）

Spinel のテストで読めないもののうち、クラス・モジュールの本体の書き方が理由のもの（196 本）を、本数の多い理由から読めるようにした。
読む側だけを直し、`Eval.lean` と定理の主張は変えない。

## 決めたこと

| 形 | 読み方 |
| --- | --- |
| `private` などの可視性が、動く途中で変わる（開き直し・本体の途中の呼び出し・`instance_exec` の中・`public_send`） | 文面の順だけで決まらなければ、いまの可視性をグローバル変数に入れ、呼び出しの前に調べる（`VisibilityPass`） |
| 入れ子のクラスの値を `puts`・`print`・式展開・`format`・`%` に渡す。本体で `self` や `name` を使う | 文字列にした後で、出したときの仮の名前を元の名前に戻す（`NamespacePass`）。幅のある `%9s` は詰める数が変わるので読まない |
| `class String::Helper`、`X = Float::INFINITY`、`class A::B`（A は Struct） | 組み込みのクラスの中のクラス、クラスでない定数の別名として読む。String を継承したクラスなど、ほかの書き方からも見えうるなら読まない |
| 別のモジュールの中にだけある同名の定数、`module M` の中の `class C < Nope` | そこからたどれないと言えるときだけ、NameError にする（`MissingConstantPass`）。モジュールを値として渡す・include・継承するところがあれば読まない |
| モジュールの `def self.append_features(b)` | `super` を呼ぶなら `included` に直す。呼ばず、ほかに何もしないなら `include` を消す（`AppendFeaturesPass`） |
| モジュールの `initialize` | include したクラスに写す（`MixinInitPass`）。写した先で定数の行き先が変わるもの、下の `initialize` が `super` で呼ぶものは読まない |
| 何度も通る、ブロックのない `Class.new(P)` | 先に作った8個のクラスを、通るたびに順に使う（`ClassNewPass`）。足りなければ対象外で止める |
| 本体の定数が作る自分のオブジェクト `ONE = new(1)` | 本体をそこで閉じ、トップレベルで代入してから開き直す（`BodyObjectPass`）。そこより後ろの `def` は、まだない |
| 例外のメッセージだけを見るファイルの `undef`・`remove_method` | `e.name` などを見なければ読む（`UndefPass`） |

## 見つけて直した、前からの誤り

| 形 | 前の誤り | 直した後 |
| --- | --- | --- |
| 後で `private` になるメソッドを、その前にも同じ名前で呼ぶ | NoMethodError の文が `undefined method` になった（読めずに隠れていたものを含む） | 呼んだときの可視性で決める |
| `to_s` と `to_ary` を定義するクラスより前に、配列の `join` や `unpack("H*")` を使う | まだないクラスを読んで NameError になった | クラスの名前を読まずに、`to_ary` を持つかを尋ねる（`OperatorPass`） |
| 例外を rescue するファイルで、クラスの本体の `include`・`attr_accessor`・`alias` より前に `new.respond_to?(:f)` と尋ねる | 後で足す名前も `true` になった | 対象外で止める（`RespondPass`） |

効果（main と比べた数、足したテストを除く）: Spinel のテストは、読めない→一致 55 本、読めない→対象外 11 本。
違う値と、一致しなくなったものは 0 本。クラス・モジュールの本体の 196 本のうちでは 40 本。

## 残り

- 条件・`begin`・式の中の `class`（約 22 本。形がばらばら）
- `undef`・`undef_method`・`remove_method` を、開き直しや計算した名前と組み合わせる形（約 12 本）
- 同じ本体の中で2度定義する `def self.f`（4〜5 本）、`each` のない Enumerable に `undef` や Method の値を合わせる形（十数本）
- 後で定数に入れる `Class.new`、1つの場所で8個より多く作る `Class.new`、`Module.new` を何度も作る形
- `Errno`・`Digest`・`Gem::Version`・`deprecate_constant`（1〜4 本ずつ）
- `Gem::Specification`・`RbConfig`・`__dir__`・`autoload` は、動かす環境で値が決まるので読まない

## 検査

- `harness/class_form_check.rb`（`make check` の `class-form-check`）: 名前の表示・別のモジュールの定数・`append_features`・モジュールの `initialize`・
  `Class.new`・本体の定数の6種類のランダムなプログラムを、CRuby と意味論で比べる。`"%9s" % [k]` で仮の名前が出る誤りと、include したモジュールの
  定数を NameError の文に書き間違える誤りは、この検査が見つけた（どちらもこの変更の途中のもの）
- `harness/visibility_check.rb`: 開き直し・本体の途中の呼び出し・`instance_exec`・`public_send`・`method_missing` を足した
- Spinel のテスト全部を、main とこの変更で読み比べ、読み方の変わったものだけを CRuby の結果と比べた
