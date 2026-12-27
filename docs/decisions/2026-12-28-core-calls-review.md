# 組み込みのクラスのメソッドと開き直しの書き換えの見直し（2026-12-28）

[組み込みのクラスの読めないメソッドを読む](2026-12-27-core-calls.md)書き換えと、[組み込みのクラスの開き直しをさらに読む](2026-12-27-core-reopen-forms.md)書き換えを
入れた後で、差分の全体を見直した。操作と置き場所を総当たりしたプログラムを CRuby と意味論で比べ、CRuby と違う値になる形を約 20 種類見つけた（前からあったものを含む）。
読む側だけを直し、`Eval.lean` と定理の主張は変えない。

## 決めたこと

同じ値になると言えるものは直し、言えないものはファイルを読まないか、対象外で止める。

クラスの木と、組み込みのモジュールの呼び出し:

| 形 | 前の誤り | 直した後 |
| --- | --- | --- |
| `END { … }`・`BEGIN { … }` の中の `A.ancestors` など | 書いた場所までの定義で答えた | END は最後の定義で答える。BEGIN は読まない |
| 定義する前のモジュールを引数にした `Object.include?(M)`・`A < M` | `false` などになった | NameError |
| `B.define_singleton_method(:superclass) { … }` のように、名前を値で書いて定義したメソッド | 組み込みの答えのまま | 書き換えない |
| Array・Module などを開いて `size`・`first`・`name` を定義したファイルの `B.ancestors.size` など | 組み込みの答えのまま | 自分のメソッドを呼ぶ |
| `Foo = A` のある名前を `module Foo` で開く | 別のモジュールになった | 読まない |
| クラスの中の `RUBY_ENGINE = "own"` | 外の `RUBY_ENGINE` も `"own"` になった | 外は処理系の名前 |
| `puts` という変数があるときの `Kernel.puts -1` | 引き算になった | 括弧をつけて呼ぶ |
| 入れ子の先読み・`(?>…)`・`a++`・括弧の中の `{n}` のある `Regexp.linear_time?` | 答えが逆になるものがあった | 規則どおりに答える。規則を確かめられない形は対象外 |
| 大きな数の `Random.urandom` | 例外の文が違った | RangeError の文を合わせる。int32 を超える数は対象外 |
| `[*$stdout]`・`Array($stdout)` | 配列になった | 読まない（CRuby は IOError） |

組み込みのクラスの開き直し:

| 形 | 前の誤り | 直した後 |
| --- | --- | --- |
| 開いたクラスの中の、ない名前（`def f = zork`） | NoMethodError になる、文面の受け手が違う | 引数も括弧もなければ NameError。文面は受け手に合わせて `main`・`nil`・`class String` などと書く |
| 開いたクラスが持たない組み込みの名前（Float の中の `size`、nil の中の `new`） | NoMethodError になる | NameError |
| 自分の `nil?` があるファイルの NoMethodError の文面 | 自分の `nil?` を呼んだ | 呼ばない |
| `to_ary`・`to_a`・`to_hash`・`coerce`・`deconstruct` などを Class・Exception・Array・Float などに足す | 組み込みの操作が中で呼ばなかった | 呼ぶところを書き出せなければ読まない |
| 自分の `to_proc` を持たない値を `&` で渡す | TypeError にならないものがあった | TypeError |
| `alias sz to_s` の `to_s` を、下のクラスが上書きしている（Object に足した別名を配列で呼ぶなど） | 下のクラスのメソッドを呼んだ | 読まない |
| `!` を定義し直したファイルの `!(1..3)` | Range の `!` と読んだ | 読まない（CRuby ではフリップフロップ） |

仕上げに、テストプログラムを混ぜる検査（`rewrite_mix_check.rb`）を種を変えて流し、前からあった誤りをもう2つ見つけて直した。

| 形 | 前の誤り | 直した後 |
| --- | --- | --- |
| モジュールのメソッドの中の `foo` を、入れたクラスの一部だけが持つ | 持たないクラスの値で NoMethodError | NameError。持つかを `respond_to?` で調べてから呼ぶ |
| 引数の合わせ方の違う Proc があるファイルの `find(-> { :none }) { … }` | find に渡した Proc まで受け取り方をそろえて、ArgumentError になった | 読めるなら元のまま読み、そろえない |

書き換えの途中で Ruby の例外になって止まるもの（読めない理由が出ない）も2つ直した。

ない名前の文面は、`Pass#described` に1つにまとめた。受け手が main かどうかは後の段（`MainSelfPass`）で決まるので、`described` は文面の終わりに目印の `#{""}` を書き、
`MainSelfPass` がそれを見つけて `main` に直す。

## 残り

- `m = M; m.name.equal?(M.name)` が false になる（CRuby は true）。モジュールの名前の String の同一性で、意味論の側の食い違いなので、`Eval.lean` を変える PR で直す
- 限りなく再帰する形は、CRuby が SystemStackError、意味論が対象外になる。前からの決まりのとおり

## 検査

- `harness/core_reopen_check.rb` に `--kind bodies`（19種類のクラスとモジュールに、26組の定義を足して使う）と `--kind names`（開いたクラスの中と外での、ない名前）を足した。
  読めない形も多く作るので、書き換えた文面は比べず、読めたものを意味論と CRuby で比べる。最後まで比べられたものが12本に1本より少なければ止まる
- `harness/core_call_check.rb` に、動く時・場所・まわりの定義で答えの変わる形を足し、`Regexp.linear_time?` の部品を増やした
- 直す前のコードでは、3つとも 20 本目までに落ちる
- `tests/programs/` に `core_call_places.rb`・`core_calls_with_own_array.rb`・`core_reopen_missing_names.rb`・`core_reopen_bare_builtin.rb`・`core_mixin_messages.rb`・
  `extended_class_messages.rb`・`ruby_engine_in_class.rb`・`module_name_lacked.rb`・`find_fallback_with_packed_procs.rb` を足した
