# オブジェクトの dup・clone と initialize_copy を読む（2026-12-24）

## 決めたこと

意味論の `dup` は、組み込みのクラスの値だけを写す。ふつうのクラスのオブジェクトの `dup` は対象外で止まり、`initialize_copy` を定義する
クラスは名前が使えないので断っていた。`Eval.lean` を変えずに、読む前の書き換え（`CopyPass`）で読めるようにする。

```ruby
class C                                  class C; def __sr_iv_a(v) = @a = v
  def initialize(a) = @a = a               def __sr_copy_dup; t = self.class.allocate; t.__sr_iv_a(@a); t.__sr_init_copy(self); t; end
  def initialize_copy(o) = @a = o.a.dup    def __sr_init_copy(o) = @a = __sr_dup_of(o.a)
end                                      end
x.dup                                    __sr_dup_of(x)
```

- `initialize` を動かさずに作る `allocate` は、既にある `OwnNewPass`（docs/decisions/2026-12-24-own-new.md）の形にする。
  `OwnNewPass` が読める形にできなければ、何も書き換えない
- `__sr_dup_of(x)` は、x のクラスで分ける。Struct と Data は、メンバーを渡して作り直す。nil・true・数・Symbol は、そのものを返す。
  ほかの組み込みの値は、元の `dup` に渡す
- `initialize_dup` と `initialize_clone` の `super` は `initialize_copy` を呼び、`initialize_copy` の `super` は何もしない。CRuby の組み込みと同じ
- `clone` は、もとが凍結していれば写しも凍結する。`freeze:` があればそれに従う
- クラスを全部定義する前に `dup` が動きうるなら、クラスの名前の文字列で分ける。まだない定数を書くと NameError になるため

### 読めるファイルにも使う

意味論は、`x.dup` を読んでから、x がふつうのクラスのオブジェクトのときに対象外で止まる。そのままで読めることは、最後まで動くことを
意味しない。そこで、この段は `SourceRewrite.fill`（そのままで読めるファイルにも当てる段）にも入れる。
写すクラスがないファイルでは、`dup` がそのものを返す値（nil・Range・Proc）がありうるときだけ書き換える。
定理の対象のファイルで読み方が変わったのは `array_rest.rb` だけで、足した関数が増えただけで仕様はそのまま通る。

## 書き換えないもの

- `extend`・特異メソッド・`instance_variables`・`Marshal` などのあるファイル（写すものが、変数と凍結のほかにもありうる）
- Array・Hash・String・例外を継承したクラスのフック
- 条件の中や、モジュールの中に書いたフック
- 名前が実行時に決まる `send` と、上の3つのフックか自分で定義した `dup`・`clone` の両方があるファイル。元の名前で呼ばれうる
- `dup`・`class`・`freeze` などの名前のメンバーを持つ Struct・Data のあるファイルと、`alias new f` のあるファイル、`ENV` の `dup`・`clone`
- 組み込みのクラスを開き直しているファイル。`class Object; def dup = super; end` だけは、元と同じに動くので外す

## 効果

1つ前の変更（docs/decisions/2026-12-24-respond-to.md）を入れた木と比べて、読み方が変わった Spinel のテストは 194 本ある。
そのうち CRuby と一致するものが 99 本から 127 本に増えた。62 本は途中で対象外になり（そこまでの出力は同じ）、4 本は断る。
読めなくなったものと、前と一致しなくなったものはない。

## 確かめ方

- `harness/copy_check.rb`（`make check` の `copy-check`、100 本）: 継承・フックと `super`・凍結・まだ値のない変数を混ぜたプログラムを作り、
  CRuby と意味論の出力を比べる。作る途中で、`freeze:` を受け取らない `initialize_clone` の例外を、そのフックを持たないクラスでも
  起こす誤りを見つけて直した。その後は、種を変えて 1,100 本で不一致 0
- `harness/source_rewrite_check.rb` で、読み方が変わった 194 本の書き換えの前後を CRuby で比べ、比べられる 186 本が全部同じ
- `tests/programs/` の `object_copies.rb`・`ticket_copy.rb` で、CRuby・Spinel・意味論の一致を確かめた

## 残り

- 凍結したオブジェクトの `defined?(@a)` は、意味論が「dangling reference」の対象外で止まる（`Eval.lean`）
- `Array#slice!(1..9223372036854775807)` は、CRuby 4.0.4 では ArgumentError、意味論では残り全部を返す（`Eval.lean`。前からある誤り）
- 組み込みのクラスを継承したクラスのフックと、`Proc`・`Enumerator`・`Method` の凍結した写し
