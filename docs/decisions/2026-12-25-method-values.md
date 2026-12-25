# メソッドを値として扱う形の残りを読む（2026-12-25）

## 決めたこと

Method の値は、[2026-12-24-instance-exec.md](2026-12-24-instance-exec.md) で、メソッドごとに代わりのオブジェクトを作る書き換え
（`harness/source_rewrite_methods.rb` の `MethodPass`）として入れた。そのとき対象外にした形を、`Eval.lean` を変えずに、
同じ書き換えを広げて読む。

| 元の形 | 扱い |
| --- | --- |
| `o.method(name)`・`K.instance_method(name)`（名前が実行時に決まる） | 名前の候補を文面から集め、候補ごとに `o.method(:f)` にして選ぶ（[`send`](2026-12-24-runtime-send.md) と同じ `SendPass`）。候補は12個まで |
| `o.method(:+)`・`o.method(:x=)`・`o.method(:[])` | 演算子・代入の形で呼ぶ |
| 組み込みのメソッドの `arity`・`parameters`・`owner`・`inspect`・`super_method`・`unbind`・`bind` | 書き換えるときに CRuby に聞いた答えを、文面に書く |
| `def f(a, k: 1, **o)` の Method | `m.call(1, k: 2)` を、書いてあるキーワードの組ごとの呼び出しにする。足りないキーワード・知らないキーワードの例外も、CRuby と同じ文にする |
| `m == n`・`eql?`・`hash`・Hash のキー | 同じ受け手の、同じ定義のメソッドかを比べる。受け手は CRuby と同じく同一性で比べる |
| `m >> f`・`m << f` | 呼び出しをつなげた lambda |
| `include` したモジュールのメソッド、`alias`、クラスの関数の `super_method` | 探す順を文面のクラスとモジュールから決める。`owner`・`name`・`original_name` も答える |
| 見つからない名前、合わない受け手への `bind`、Method にないメソッド | CRuby と同じ NameError・TypeError・NoMethodError |
| `m.is_a?(Method)`・`when Method`・`m.class` | 代わりのオブジェクトのクラスで判定し、表示は CRuby の名前にする |
| `Tax.method(:f).call(x)`（ファイルのクラスの関数） | `Tax.f(x)` |

呼び出しより後で定義するクラスは、CRuby でもまだない。受け手のクラスを調べる式には、その時点で定義が済んでいるクラスだけを定数で書き、
後のクラスは名前で比べる。

書き換えた文面に `arity` や `super_method` という語が残ると、後の段が「メソッドの形を調べるファイル」とみなして諦める。Method だけが持つ
メソッド（`unbind`・`bind_call` など）は別の名前に替え、後の段には、答えが文面に書いてあることを `Pass#asks_shape?` で伝える。

## 意味論の対象外で止まるとき

- `source_location` と、自作のメソッドの `inspect`。どちらもファイルの位置が入る
- 受け手が大きい整数・Float・String・Range で、値が等しい2つの Method の `==`。CRuby では、同じオブジェクトかどうかで答えが変わる
- 演算子を定義したファイルでの Method の `==`
- 省略できる引数があるメソッドの Method を、`&m` で組み込みのメソッドに渡す形の一部
- 6個より多い引数を `*xs` で渡す形（書き方によっては8個まで動く）

## 読まないとき

- `private`・`undef`・`define_method`・`prepend` など、見つかるメソッドを文面から決められないファイル（前と同じ）
- キーワード引数のあるメソッドが上のクラスにもあり、`super_method` で両方を呼ぶ形
- `bind_call` や `[]` にキーワードを渡す形、`**h` を渡す形

## 確かめ方

- `harness/method_value_check.rb`（`make check` の `method-value-check`）: クラスの並び・引数の形・受け手・聞くことをランダムに組み合わせ、
  CRuby と意味論で比べる。シードを替えて 880 本を流し、直した後の違いはない
- `harness/source_rewrite_check.rb`: 書き換えの前後を CRuby で動かして比べる
- `tests/programs/` の `method_value_calls.rb`・`method_value_facts.rb`・`tax_method.rb`: CRuby・Spinel・意味論で比べる

ランダムな検査で見つけて、この変更の中で直した誤り:

- キーワードを取らないメソッドに `m.call(k: 1)` と渡すと、CRuby では最後の引数が Hash になるが、数の誤りになっていた
- 必須のキーワードがあるメソッドの、数の誤りのメッセージに `; required keyword: k` がなかった
- UnboundMethod どうしの `==` が、別に作った値だと false になっていた

`method`・`instance_method` を含む Spinel のテスト 5,604 本を、書き換えの前後で比べて直した誤り 15 本のうち、主なもの（どれも、いまの意味論は
その前に対象外で止まるか読めないので、間違った出力にはなっていなかった。ほかの書き換えが広がると届きうるので、いま直した）:

- `[1, 2].each_with_index.map(&m)` は値を2つ渡すが、1つにしていた
- 下のクラスの `alias` で上書きしたメソッドの代わりに、上のクラスのメソッドを呼んでいた
- 後で実行される `def self.f`（関数の中の def など）を、もうあるものとして呼んでいた
- `m.respond_to?(:[])` と、書き換えが作った NameError の `name` は、代わりのオブジェクトでは答えられないので、対象外で止める

順番待ちのほかの変更と合わせた木で、Spinel のテストを2本ずつつなげて CRuby と比べ、直した誤り（どれも間違った出力になっていた。
例は `harness/rewrite_mix_check.rb` の `FIXED` に入れた）:

- メソッドの中の `method(:f)` が、後で定義する下のクラスのオブジェクトから呼ばれると、上のクラスの Method を返していた
- トップレベルに同じ名前の `def` があるのに、`super_method` を nil にしていた。いまは対象外で止める
- `class String` などを開き直したファイルで、`"abc".method(:upcase)` が NameError になっていた
- トップレベルの `def` を2度書いたファイルで、前の定義の Method が後の定義を呼んでいた。いまは読まない
- `3 < o` の `o` のクラスに `method_missing` があると、CRuby は `coerce` を尋ねるが、尋ねていなかった（この変更の前からあった誤り。
  `source_rewrite_missing_flow.rb`）

レビューの指摘から直した誤り（例は同じく `FIXED`）:

- 上のクラスの同じ名前の関数を上書きしたクラスで、`B.method(:f) == B.method(:f).super_method` が true になっていた
- `o.method(:[]=).call(i, v)` と `o.[]=(i, v)` の値が、メソッドの返した値でなく v になっていた。逆に、クラスの関数の `C[i] = v` の値は、v でなく
  メソッドの返した値になっていた（後の2つは `source_rewrite_operators.rb` に前からあった誤り）
- `o.method(x)` の x が、`==` を定義した String でも Symbol でもない値だと、候補の名前と等しいとみなすことがあった。いまは対象外で止める
- まだ定義していないクラスの関数の `C.method(:f).call(x)` が、NameError より先に x を評価していた。いまは対象外で止める

## 見つけた Spinel との違い

報告候補の下書きはまだ作っていない。

- 引数の数の誤りのメッセージで、`:ab.method(:to_s).call(1, 2)` は CRuby では `expected 0`、Spinel では `expected 0..1`
- 組み込みのメソッドの `inspect` に、CRuby は `<internal:numeric>:137` のような位置を付け、Spinel は付けない

## 数

Spinel のテスト全部を、main（1aad683f）とこの変更で1本ずつ読み、読んだ結果が変わった 239 本を CRuby と比べた。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 75 | 157 |
| 不一致 | 0 | 0 |
| 意味論の対象外 | 65 | 80 |
| 20秒で終わらない | 0 | 2 |
| 読めない | 99 | 0 |

前に一致していたもので、一致しなくなったものはない。読めなくなったものもない。20秒で終わらない2本は前は読めなかったもので、
時間を延ばすと、途中まで CRuby と同じ出力を出して対象外で止まる。

#541・#542 が入った main（0b29853c）に載せ替えた後も、読んだ結果が変わった本数（239 本）と、この変更の後の分類は同じだった。
