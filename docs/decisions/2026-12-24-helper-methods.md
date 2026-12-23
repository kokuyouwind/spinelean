# 多重代入・組み込みのメソッド・`Hash.new` のブロックなどを、書き換えて読む（2026-12-24）

## 決めたこと

Spinel のテストで読めない理由を数え、多い順に、[読む前の文面の書き換え](2026-12-23-source-rewrite.md)と `harness/ast.rb` で読めるようにした。
意味論（`Eval.lean`）は変えない。`Eval.lean` を変えないと読めないものと、ほかの作業で扱っているもの（ブロックと proc の引数、
値オブジェクトの `==`・`hash`、String の encoding）は、数だけを下の表に残す。

例えば、要素を入れ替えるメソッドは次のように読む。

```ruby
xs[i], xs[j] = xs[j], xs[i]            # 元
t = [xs[j], xs[i]]; xs[i] = t[0]; xs[j] = t[1]   # 読む形（t は __sr_1）
```

意味論にない組み込みのメソッドの形は、Ruby で書いた定義をファイルの最初の文の前に置き、その呼び出しにする。
ブロックはそのまま渡すので、中の `break`・`next`・`return` は書いたとおりに動く。

```ruby
h.fetch(k) { 0 }                       # 元
__sr_fetch(h, k) { 0 }                 # 読む形
```

### `harness/source_rewrite_forms.rb`

| 元の形 | 書き換えた形 | 段 |
| --- | --- | --- |
| `a[i], o.x = …`・`(a, b), c = …`・`$g, A = …`、値を使う多重代入 | 左辺の受け手と添字、右辺の順に読み、1つずつ代入する文 | `MultiPass` |
| `fetch(k) { }`、`merge`・`merge!`・`update` のブロック、`product { }`、`clone`、`Integer.sqrt`、`Hash[xs]` | `__sr_…` の呼び出し | `HelperPass` |
| `lines(chomp: true)`、`round(half: :even)`、`Rational(x, exception: false)`、`push(1, k: 2)` など | キーワード引数のない呼び出し | `HelperPass` |
| `$stdout.puts`、`fail`、`Object.new` | `puts`、`raise`、空のクラスの `new` | `HelperPass` |
| `return to_enum(:each) unless block_given?` | ブロックなしで呼ばれたときだけ、意味論の対象外で止まる | `HelperPass` |
| トップレベルの `def C.f`・`def o.f`・`def self.f` | クラスの中の def、`o` だけのクラス、トップレベルの def | `SingletonPass` |
| `C.new(…) { … }` | `initialize` を別の名前のメソッドにして、`C.new` の後に呼ぶ | `InitPass` |

### `harness/source_rewrite_dispatch.rb`

| 元の形 | 書き換えた形 | 段 |
| --- | --- | --- |
| `Hash.new { \|h, k\| … }` | ブロックを入れた目印のオブジェクトを既定値にする。`h[k]` は、目印が返ったらブロックを呼ぶ `__sr_at(h, k)` | `DefaultProcPass` |
| `o.public_send(:f, x)`・`o.public_send(m, x)` | `o.f(x)`・`o.send(m, x)`（private のメソッドの名前なら対象外で止まる） | `DispatchPass` |
| `o.method(:f).call(x)`・`m = o.method(:f)` | `o.f(x)`・同じ引数を渡す lambda | `DispatchPass` |

目印を既定値にするので、`merge` などが既定値を引き継ぐかどうかは、意味論が値の既定値について持っている決まりがそのまま使われる。

### ほかの段と `harness/ast.rb`

- `CasePass`: `when Integer`・`when nil`・`when x`・`when /re/` などのパターンを持つ `case` を `if` にする
- `YieldPass`: クラスの関数が受け取る `&b`、受け取ったブロックをこのファイルのメソッドに渡す形
- `RootInitPass`: いちばん上のクラスの `initialize` の `super()`
- `harness/ast.rb`: モジュールとクラスの関数へのブロック、値が2つ以上の `return`・`next`・`break`、`**=`、並べて書いた文字列リテラル、
  リテラルのブロックを渡す `super`

## 書き換えないとき

- 使う組み込みのメソッド（`each`・`[]`・`key?` など）を、ファイルが組み込みのクラスに定義し直している
- `merge` のブロックが、渡るキーの同一性を見る、キーに使っている変数の中身を変える、または `Fiber` の中で止まりうる
- `clone` は、特異メソッドや `initialize_clone` があるとき、`OpenStruct`・`Queue` を使うとき
- `Hash.new` のブロックは、既定値を `h[k]` のほかの書き方で読みうるとき（`dig`・`values_at`・`default_proc`・`&h`・`"%{k}" % h`・`gsub(re, h)`）
- 受け取ったブロックを渡す形は、`instance_eval` などが self を変えうるとき
- クラスのパターンは、`BasicObject` の子や、自分で定義した `===`・`is_a?` があるとき
- `$stdout.sync = true` などは、`fork`・`spawn` があるとき（出力の順が変わる）

どれも `source_rewrite_check.rb` を全部流して違いが出たものから決めた。途中の版で見つかった違いは、2回で合わせて 49 本だった。
`&b` を `yield` に直す形の2つ（`f(&nil)` で呼ばれるときと、`each_with_index.map(&b)` のように値が2つ渡るとき）は、`splat_check.rb` のランダムな
プログラムで見つけた。

## 結果

`harness/coverage.rb spinel`、16,921 本。「前」は、この変更を足す前の main（ブロックと proc の引数の変更 2026-12-24-proc-parameters.md・2026-12-24-proc-keywords.md が入ったもの）の docs/coverage/spinel.md の数。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 3966 | 4313 |
| 不一致 | 0 | 0 |
| 仕様差 | 8 | 8 |
| fuel 切れ | 37 | 41 |
| 意味論の対象外 | 1990 | 2202 |
| 読めない | 10920 | 10357 |

前に一致していて、一致しなくなったものはない。「後」は1本の制限時間を 30 秒（既定は 20 秒）にして数えた。`cmethod_chain_reachability.rb` が 20 秒近く
かかり、数えるたびに変わるため。

## 残したもの

まだ読めない理由を、1本の中の理由を全部調べて数えた。「それだけ」は、読めない理由がその1種類だけのファイルの数で、
直せばそのファイルが読めるようになる。「含む」は、ほかの理由もあるファイルを合わせた数。

| 理由 | それだけ | 含む | `Eval.lean` の変更 |
| --- | ---: | ---: | --- |
| 組み込みのメソッドのキーワード引数（`round(n, half:)`・`each_line(sep, chomp:)`・`sample(random:)` など1〜18 本ずつ） | 129 | 1098 | 形による。`round(n, half: :even)` と乱数は要る |
| 定数の呼び出しのブロック。`Thread.new` 40、`Hash.new` 23、`Fiber.new` 8 など | 92 | 1124 | `Thread`・`Fiber` は設計から。`Hash.new` の残りは、既定値を別の書き方で読むもの |
| 正しくない UTF-8 の文字列、`pack`、`setbyte` | 133 | 315 | 要る（encoding の作業で扱う） |
| `==`・`===` の定義、値の `hash` | 93 | 286 | 要る（値オブジェクトと case/when の作業で扱う） |
| 残った引数の形（キーワード 30 / 642、可変長 25 / 102、`&b` 14 / 36、既定値 8 / 39） | 77 | 819 | 多くは、呼び出す所や渡すキーが文面から決まらないもの。意味論がキーワードの引数や Proc の引数の形を持つなら要る |
| `Enumerator.new { \|y\| … }` | 57 | 116 | 要る |
| 組み込みのクラスを開く形のうち、`Range`・`Object`・`Array` | 107 | 644 | `Range#each` などを差し替える形は、組み込みのメソッドが中で呼ぶので要る |
| `o.method(:f)` の `arity`・`owner`・`super_method` などと、組み込みのメソッドの Method | 46 | 337 | Method の値を持つなら要る |
| 組み込みのクラスの継承のうち、`String`・`Array` | 45 | 305 | 一部は書き換えで広げられる |
| クラスの継承でない `super`（モジュールの中など） | 30 | 404 | モジュールの `super` は、祖先の並びを持つなら要る |
| `require`（`set`・`stringio` などのほかのライブラリ） | 26 | 677 | 要らないものと、`socket` など設計からのものがある |
| 名前を見せる `Object.new` | 25 | 210 | 要らない（番地を出すものは対象外） |
| `Regexp.new` | 25 | 70 | 値の決まった文字列なら要らない |
| モジュールの本体の文 | 24 | 913 | 要らない |
| `strftime`・`localtime` | 32 | 63 | 要る（時刻の設計から） |
| `rand`・`sample` | 38 | 106 | 要る（乱数の設計から） |
| `instance_exec`・`instance_eval` | 34 | 233 | 要る（ブロックの self を変える） |

`含む` の数は、行の中の理由ごとの数を足したもの（1本が2つの理由を持てば2回数える）。

読めても意味論の対象外で止まるもので多いのは、Bignum のリテラルと `rescue` が両方あるプログラム 89 本、`String#<<` に2つ以上渡す形など 67 本、
Proc を `&` で渡す形 107 本、`self` を持たないところの `self` 44 本（`Rational("1/3")` を含む）、`Hash#dup` 37 本。どれも `Eval.lean` の変更が要る。

## 確かめ方

- `harness/source_rewrite_check.rb` を引数なしで流し、文面が変わる 5,465 本の前と後を CRuby で動かした。比べられない 189 本を除いて全部同じだった。
  その後の `YieldPass` の直しと 2026-12-24-proc-keywords.md の取り込みで、文面が変わった 48 本と 215 本も、動かして同じだった
- `harness/helper_check.rb`（`make check` の `helper-check`）が、書き換える形の呼び出しに、出力や受け手の書き換えを混ぜたランダムなプログラムで、
  前後の出力を比べる。シード 1・2 の 8,000 本のうち、書き換わって動いた 3,433 本は全部同じだった
- 新しく読めた Spinel のテストを意味論の Spinel モードで動かし、期待する出力と違うものがないことを確かめた
- `tests/programs/` に足した 8 本（`multi_write_targets.rb`・`case_class_pattern.rb`・`hash_default_block.rb`・`builtin_call_rewrites.rb`・
  `method_by_name.rb`・`singleton_defs.rb`・`module_function_blocks.rb`・`swap_items.rb`）で、CRuby・Spinel・意味論の一致を確かめた

試したプログラムで同じに動くことまでで、書き換えの正しさの証明ではない。
