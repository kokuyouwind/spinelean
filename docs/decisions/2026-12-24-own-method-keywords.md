# キーワード引数を受け取らない自作のメソッドに渡すキーワードを読む（2026-12-24）

## 決めたこと

`target.update(step: n)` の `update` を、このファイルのクラスも Hash も持っていると、文面からは呼び出し先が決まらない。
[2026-12-24-builtin-keywords.md](2026-12-24-builtin-keywords.md) では読まなかったこの形を、
[読む前の文面の書き換え](2026-12-23-source-rewrite.md)で読む。意味論（`Eval.lean`）は変えない。

Ruby は、キーワード引数を受け取らないメソッドにキーワードを渡すと、1つの Hash にまとめて最後の引数にする。だから、来る可能性のあるメソッドの
どれもがキーワード引数を受け取らないなら、呼び出し先を決めなくても、同じ文面に書き換えられる。

```ruby
target.update(step: n)      # 元
target.update({step: n})    # 読む形
```

### 書き換える形

| 元の形 | 書き換えた形 |
| --- | --- |
| `x.m(k: v)`・`m(k: v)` | `x.m({k: v})` |
| `x.m(a, *xs, **h, &b)`・`**f(x)`・`**nil` | 受け手・引数・Hash・ブロックを順に変数に入れ、Hash が空なら渡さず、空でなければ最後の引数にする |
| `C.new(**h)`（`C` はこのファイルのクラスで、`initialize` がキーワード引数を受け取らない） | 同上 |
| `k.new(*a, **kw)`（`k` はローカル変数） | `kw` が空なら `k.new(*a)`。空でなければ意味論の対象外で止まる |
| `Hash.new(x, **opts)` | `capacity:` のほかのキーワードと、Integer でない `capacity:` の例外を出してから、`Hash.new(x)` |
| `x.class.new(k: v)` | `x.class` を、同じメンバーを持つ `Data.define` のクラスと順に比べ、当たったものの `new`。どれでもなければ意味論の対象外 |

### 書き換えるための条件

- その名前を定義しているのが `def` だけで、どの `def` にもキーワード引数・`**opts`・`...` がない（`plain_names`）。`attr_reader`・Struct のメンバー・
  `define_method` で定義した名前は除く
- 組み込みの同じ名前のメソッドも、キーワードを最後の引数の Hash として受け取る（`own_target?`）。`round`・`clone`・`sample` のようにキーワード引数を
  受け取るもの（`TAKING`・`KEYWORDED`）は除く。この表は `builtin_keyword_check.rb` が、組み込みの値 26 種類に渡して確かめる
- `Set#merge` はキーワードを断るので、`Set` か `to_set` が出てくるファイルの `merge` は除く
- `to_proc` を定義するファイルの `**h` と `&x` の組み合わせは除く（`x.to_proc` が h を変えると、変えた後の Hash が渡る）

## 結果

`harness/coverage.rb spinel`、16,921 本。「前」は 2026-12-24-builtin-keywords.md が入った main の数。1本の制限時間はどちらも 30 秒。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 4333 | 4351 |
| 不一致 | 0 | 0 |
| 仕様差 | 8 | 8 |
| fuel 切れ | 41 | 41 |
| 意味論の対象外 | 2232 | 2241 |
| 読めない | 10307 | 10280 |

「後」は、書き換えた後の文面が前と変わる 80 本だけを動かし直し、ほかは前の結果を使って数えた。文面が同じなら、読む形も結果も変わらない。
前に一致していたファイルで、文面が変わったものはない。

読めない理由がキーワード引数だけのファイルは 89 本から 62 本になった。下の 28 本のうち 23 本と、ほかの4本（一致2本、対象外2本）が読めるようになった。

2026-12-24-builtin-keywords.md に残した 28 本の行き先:

| 行き先 | 本数 |
| --- | ---: |
| 一致 | 16 |
| 読めるが、意味論の対象外で止まる | 7 |
| 読めない | 5 |

## 残したもの

28 本のうち、一致しない 12 本の理由。

| 形 | 本数 | `Eval.lean` の変更 |
| --- | ---: | --- |
| 引数にブロックを取る `Hash#merge`・`update`（`{ |k, a, b| … }`・`&f`）を、受け手のクラスが決まらないまま呼ぶ | 4 | 要る |
| `initialize` の中から、自分のほかのメソッドを呼ぶ | 1 | 要る |
| ユーザーのオブジェクトどうしを、定義していない `==` で比べる（`merge` の結果の表示） | 1 | 要る |
| `&` を、`&b` を受け取らないメソッドに渡す | 1 | 要る |
| `def to_hash` を持つオブジェクトへの `**obj` | 1 | 要らない（`**` の前に `to_hash` を呼ぶ関数を足す） |
| `rand` を `Kernel` のものとして呼ぶ | 1 | 要る（乱数の設計から） |
| `keyword_init:` の Struct のクラスを表示する | 1 | 要る（クラスが `keyword_init` を覚える） |
| `clone`・`dup` を定義したクラスと `clone(freeze:)` | 1 | 要らない（受け手のクラスで分ける） |
| `String.new` の、計算した `capacity:`・`encoding:` | 1 | 形による |

## 見つけた Spinel の違い

`def f(*a, **o) = Hash.new(*a, **o)` を定義すると、別のメソッドの `*a` に入れた Integer が Symbol になる。CRuby と違う最小の例を
`tests/programs/spinel_bug_hash_new_splat.rb` に置いた。

受け手の型が決まらず、自作のクラスにも同じ名前のメソッドがあると、`Hash#update` を引数なしで呼ぶような正しい呼び出しが NoMethodError になる
（`tests/programs/spinel_bug_poly_builtin_arity.rb`）。

## 確かめ方

- `harness/source_rewrite_check.rb` を引数なしで流し、文面が変わる 5,623 本の前と後を CRuby で動かした。比べられない 238 本を除いて、違ったのは
  `kwsplat_split_block_kinds.rb` だけだった（上の `to_proc` の条件は、これで足した）。直した後、このファイルは同じになった
- `harness/builtin_keyword_check.rb` に、`merge`・`update`・`fetch` などを定義したクラスと組み込みの値を混ぜ、`k: v`・`**h`・`*xs`・ブロックを渡す
  ランダムなプログラムを足した。シード 21〜23 の 3,600 本は全部同じだった。
  同じ作り方の小さいプログラム 160 本を、CRuby・Spinel・意味論でも比べた。読める 73 本で、意味論が CRuby と違う値を出すものはなかった（54 本は途中で
  意味論の対象外になり、そこまでは同じ）。上の2つ目の Spinel の違いは、これで見つかった
- `tests/programs/` に足した `own_method_keywords.rb`・`class_value_keywords.rb`・`hash_new_keywords.rb`・`meter_update.rb` で、CRuby・Spinel・
  意味論の一致を確かめた

試したプログラムで同じに動くことまでで、書き換えの正しさの証明ではない。
