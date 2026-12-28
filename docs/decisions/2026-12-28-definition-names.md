# メソッドの定義のしかたをさらに読む（2026-12-28）

Spinel のテストと bootstraptest で読めないもののうち、メソッドの定義のしかたが理由のもの（230 本）を、本数の多い理由から読めるようにした。
読む側だけを直し、`Eval.lean` と定理の主張は変えない。

## 決めたこと

| 形 | 読み方 |
| --- | --- |
| `alias << add`・`alias_method :[]=, :put` | 演算子の定義として扱う（`OperatorPass`） |
| 演算子を定義したファイルの `o.send(m, …)`（m は実行時に決まる） | m が演算子の名前なら、変えた後の名前にして送る。中で演算子を呼ぶ組み込みのメソッドの名前（`sum`・`sort` など）なら対象外で止める |
| `initialize` を書いた `Data.define` | ふつうのクラスに直す（`DataBasePass`）。`new` の順番の引数はキーワードにして `initialize` へ渡し、`with` は写しに `initialize` を呼び直す |
| 同じファイルに `instance_variable_set(:@x, …)` のある Struct・Data のクラス | 名前が文面に書いてあれば、ふつうのクラスに直してよい。計算した名前は読まない |
| `class << self; alias new build; end` | `build` の定義を `new` の名前で写す（`AliasCopyPass`）。`super` を含むものは写さない |
| `o = allocate; o.send(:initialize, …); …` | 組み込みの `new(…)` に直す（`OwnNewPass`） |
| トップレベルの `public :f`・`public` の後の `def` | Object を開いて定義する（`PlainFormPass`） |
| 条件の中の `initialize`・`respond_to_missing?`、ほかのクラスに同じ名前の alias や attr のある条件の中の `def`、`p(def f; end)` | 条件の中の `def` として読む（`DynamicDefPass`） |
| 破棄される場所の `(…; super(…))` | `harness/ast.rb` が文の並びとして読む |

同じ値になると言えないもの（自分の `new`・`clone` を持つ Data など）は、読まない。

## 見つけて直した、前からの誤り

| 形 | 前の誤り | 直した後 |
| --- | --- | --- |
| 上の `initialize` がキーワードを取り、下の `initialize` が引数のない `super` を呼ぶ | 上だけを順番の引数に直して、ArgumentError になった | 下の `initialize` も直せるときだけ直す |
| キーワードを取るメソッド `log` のあるファイルの `Math.log(7.5)` | 組み込みの関数にも、空のキーワードの Hash を渡して TypeError になった | 組み込みのクラス・モジュールの関数だと文面で決まる呼び出しは、書き換えない |
| `S = Struct.new(:a)` を `class S` で開き直し、NoMethodError を rescue する | メンバーが「ないメソッド」になった | メンバーを、あるメソッドに数える |
| `[]=` を alias で定義し、`o.send(m, i, v)` で呼ぶ（m は実行時に決まる） | 書き換えた文面では、代入の式の値（v）になった（読めずに隠れていた） | メソッドの値のまま |
| 条件の中の `def` が置き換えるメソッドを、下のクラスが `super` で呼ぶ | 書き換えた文面では、置き換える前のメソッドを呼んだ（読めずに隠れていた） | `super` を書き換えない |
| 自分の `slice_after` を定義したファイルの `xs.slice_after { … }`（xs は配列） | ArgumentError になった | 読まない |
| モジュールの中のクラスと、名前のない `Struct.new` が同じファイルにあるときの、Struct の表示 | 仮の名前（`Class::1`）が出た | 名前なしで出す |
| `+` を定義したクラスのあるファイルの、空の Range の `sum(-0.0)` | -0.0 になった | 0.0 |
| 条件の中の `def` と同じ名前を、`private :f` が別のところで指す。トップレベルの条件の中の `def` と同じ名前を、Object を開いて定義する | 見え方や、どちらの定義が残るかを写せていなかった | 読まない |

効果（main と比べた数、足したテストを除く）: Spinel のテストは、読めない→一致 52 本、読めない→対象外 8 本。違う値と、一致しなくなったものは 0 本。

## 残り

- 組み込みのクラスの開き直しと、ファイルに足したクラスが重なる形、`instance_exec` の中の受け手のない呼び出し、`send`・`module` などの名前のメソッド
- `Eval.lean` が要るもの: 大文字で始まる名前のメソッドを、実行時に決まる名前で呼ぶ形
- トップレベルの `def upcase(n)` のように、組み込みのメソッドと同じ名前のメソッドがあるとき、持たない値（nil・true・Symbol・Array など）に呼んだ NoMethodError の文が
  `undefined method` になる（CRuby は `private method 'upcase' called for nil`）。前からの誤りで、`Eval.lean` を変える PR で直す
- 手間のわりに増えないもの: それぞれ1〜3本ずつ

## 検査

- `harness/definition_check.rb --kind aliases`: alias の演算子、`alias new`、トップレベルの `public`、条件の中の定義を組み合わせたランダムなプログラム
- `harness/struct_base_check.rb --kind data`: `Data.define` をふつうのクラスに直す書き換えのランダムなプログラム
- `Math.log` の行と下の6行は、この検査と、テストプログラムを混ぜる検査（`rewrite_mix_check.rb`）・Spinel のテストの書き換えの検査が見つけた
- Spinel のテスト全部を、main とこの変更で読み比べ、読み方の変わったものだけを CRuby の結果と比べた
