# 小さな書き方と、組み込みのクラスの演算子の置き換えを読む（2026-12-25）

## 決めたこと

[クラス変数の変更](2026-12-25-class-statements.md)の後、CRuby の bootstraptest 1,686 件のうち、まだ一致していない 371 件の理由を数え直した。
`Eval.lean` を変えずに読めるものを、件数の多い順に書き換えで読む。

| 書き方 | 読み方 | ファイル（`harness/`） |
| --- | --- | --- |
| `[1, **h]`・`[1, *X.new]`・`x[*i] = v`・`x[*i], y = v`・`s[0, 1] \|\|= v`・`f(1, *[])` | 同じに動く書き方 | `source_rewrite_plain_forms.rb` |
| 印のない `catch { \|t\| … throw t, v }` | 名前の印 | 同じ |
| トップレベルの `define_method(:f) { … }`・`public def f` | `class Object` の def。外側の変数はグローバル変数 | 同じ |
| 組み込みのクラスの `attr_reader`・`attr_writer`・`attr_accessor` | def | 同じ |
| `[A, B].each { \|k\| k.class_eval("…") }` | クラスごとの `class_eval` | 同じ |
| 必須でない引数の後ろに必須の引数があるメソッドの `super` | 引数を書いた `super(a, b)` | 同じ |
| `def self.f(...) = super` | 親のクラスの関数の呼び出し | 同じ |
| `X = Module.new { … }` | `module X` | `source_rewrite_class_new.rb` |
| 先に呼んだ後で置き換える組み込みのメソッド、`!`・`=~` の置き換え、足したメソッドの `*xs` での呼び出し | 置き換えが済んだかを覚える変数を見て、呼び分ける | `source_rewrite_core.rb` |
| クラスのあるファイルの、トップレベルの `@x` を読む def | グローバル変数 | `source_rewrite.rb` |

次の文は、プログラムの結果を変えないので、何もしない文として読む。

- `RubyVM::YJIT.simulate_oom! if defined?(RubyVM::YJIT)` など、JIT への指示
- `Object.send(:remove_const, :NilClass)`。`TrueClass` と `FalseClass` も同じ。名前がほかに出てこないときだけ
- 配列か Hash に足した、どこでも呼ばない特異メソッド

### 先に呼んだ後で置き換える形

`def lt(x) = x < 10; lt(2); class Integer; def <(o) = false; end; lt(2)` の `x < 10` は、1度目は組み込みの `<`、2度目は置き換えた `<` を呼ぶ。
どちらを呼ぶかは文面の位置では決まらない。そこで、クラスを開いたところで `true` にする変数を置き、呼ぶときに見る。
使うのは、置き換えが1か所で、ほかのクラスの同じ名前と重ならないときだけ。`==`・`<=>`・`to_s` は、組み込みが中で呼ぶので使わない。

## 直した誤り

- 実行時に決まる条件の中の def を持つモジュールをクラスに extend し、その def が動かなかったとき、`NoMethodError` の文面が
  `for an instance of Class` になっていた。CRuby と同じ `for class E` にする
- `class Object` などに足した def の中の `defined?(@x)` は、main の `@x` を調べる文面になりえたので、読まない

## 読まないもの

- `Ractor`（約 35 件。固定している Spinel にもない）・`TracePoint`・`RubyVM::InstructionSequence`・`fork`・`autoload`
- 繰り返しの中の印のない `catch` で、中のブロックから `throw` するもの。入れ子のときに、名前の印では届く先が変わる
- 前に呼んだ後で2度以上置き換える形、置き換えを `undef` で取り消す形

## 結果

クラス変数の変更の木（`dc97dd84`）と比べた。

- CRuby の bootstraptest: 1,686 件のうち、一致が 1,315 件から 1,379 件に、読めないものが 330 件から 262 件になった。違う値は 0（時間切れの 3 件は前と同じ）
- Spinel のテスト: 一致が 22 本増えた。途中で意味論の対象外になるものが 5 本増えた。読めなくなったものと、違う値は 0
- 誤りやすい形を約 97 本、手で書いて CRuby と比べた。違いは 0
- `harness/plain_form_check.rb` を種を変えて約 2,700 本流した。途中で1種類の違い（`empty?` を置き換えたファイルの `[1, **h]`）を見つけて直し、
  その後の違いは 0。読めないものは約 15%
- 書き換えの前後を全部のテストで比べる検査で、6種類の違いを見つけて直した。`#!ruby -n` で動かすファイルの `$_`、クラスの値が持つ `@x` など
