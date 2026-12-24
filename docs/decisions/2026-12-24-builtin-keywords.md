# 組み込みのメソッドに渡すキーワード引数を、書き換えて読む（2026-12-24）

## 決めたこと

`round(half: :even)`・`lines(chomp: true)`・`push(k: 1)` のように、組み込みのメソッドに渡すキーワード引数を、
[読む前の文面の書き換え](2026-12-23-source-rewrite.md)で、キーワード引数のない同じ動きの Ruby にして読む。意味論（`Eval.lean`）は変えない。

```ruby
amount.round(-2, half: :even)          # 元
__sr_round_to(amount, -2, :even)       # 読む形
```

`__sr_round_to` は、組み込みの `round`・`truncate` と四則だけで書いた関数で、使うファイルの最初の文の前に置く。
受け手のクラスは文面から決まらないので、関数が実行時に見る。関数が扱わないクラスなら、意味論の対象外で止まる。

[2026-12-24-helper-methods.md](2026-12-24-helper-methods.md) の `HelperPass` にあったキーワード引数の書き換え（桁なしの `round`、`lines` など）と、
`CallPass` にあった `merge(k: v)` は、この段に移した。値の決まったキーワードだけだったのを、変数の値・`**h`・桁数や区切りつきの形に広げている。

### `harness/source_rewrite_builtin_keywords.rb`（`BuiltinKeywordPass`）

| 元の形 | 書き換えた形 |
| --- | --- |
| `x.round(half: m)`・`x.round(n, half: m)` | `__sr_round(x, m)`・`__sr_round_to(x, n, m)`。Integer・Rational は正確な計算、Float は CRuby の `round_half_even`・`round_half_down` と同じ手順 |
| `lines`・`gets`・`readline`・`readlines` の `chomp:`（区切りの文字列つきも） | 区切りを自分で落とす `__sr_lines` など |
| `each_line(chomp: true) { … }`、値を順に読むだけの `each_line(chomp: true).map { … }` | `__sr_lines(…).each { … }` |
| `unpack(f, offset: n)`・`unpack1(f, offset: n)` | `byteslice` してから `unpack` |
| `named_captures(symbolize_names: b)` | キーを Symbol にした Hash |
| `clone`・`clone(freeze: b)` | `dup` と `freeze` |
| `Rational(x, exception: b)`・`Complex(x, exception: b)`（2引数も） | 例外を受けて nil にする関数 |
| `String.new(s, capacity: n)`・`encoding:`、`Hash.new(capacity: n)` | 動きを変えない指定を落とす |
| `push`・`merge`・`include?`・`p` などに渡す `k: v`・`**h` | 1つの Hash を最後の引数にする。`**h` が空なら何も渡さない |
| `format("%<a>d %{b}", a: 1, b: 2)`・`"%{b}" % {b: 2}` | 順番の引数を使う書式 |

受け取るキーワードの名前が違うときの ArgumentError も、CRuby と同じメッセージで出す。

### `harness/source_rewrite_struct_keywords.rb`（`StructKeywordPass`）

`Struct.new(:a, :b, keyword_init: true)` の `keyword_init:` を外し、`K.new(b: 1, a: 2)` を位置の引数にする。順番が違う・`**h` を渡す・
知らないキーワードがあるときは、CRuby と同じ検査をする関数を通す。

## 書き換えないとき

- 同じ名前のメソッドを、このファイルが `def`・`attr_reader`・`define_method`・Struct のメンバーなどで定義している、または `method_missing` がある
- 組み込みのクラスを開く・継承する、`prepend`・`refine` を使う（関数の中で呼ぶメソッドが差し替わる）
- Hash を渡す形は、受け取った Hash を値として扱うと確かめたメソッドの表（`HASHES`）にあるものだけ。表は `builtin_keyword_check.rb` が CRuby で確かめる。
  クラスの関数（`Time.at`・`Dir.entries`）と、`each` を自分で定義したクラスの Enumerable のメソッドは除く
- `clone` は、特異メソッド・`extend`・`compare_by_identity` など、中身と凍結のほかに写すものがありうるとき
- `keyword_init:` は、クラスを値として見せる（`p K`・`x.class`）、継承する、`initialize` を定義するとき

`half: "EVEN"` のように大文字の混じったモードは、意味論の対象外で止める。CRuby は受け取り、Spinel は ArgumentError にする。
桁のない `Integer#round` に知らないモードを渡したときも同じ（CRuby は値をそのまま返し、Spinel は ArgumentError にする）。

どれも、Spinel のテスト全体の前後の比較とランダムなプログラムで違いが出たものから決めた。

## 結果

`harness/coverage.rb spinel`、16,921 本。「前」は 2026-12-24-helper-methods.md が入った main の数。1本の制限時間はどちらも 30 秒。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 4313 | 4333 |
| 不一致 | 0 | 0 |
| 仕様差 | 8 | 8 |
| fuel 切れ | 41 | 41 |
| 意味論の対象外 | 2202 | 2232 |
| 読めない | 10357 | 10307 |

前に一致していて、一致しなくなったものはない（書き換えた後の文面が前と変わる 265 本を1本ずつ比べた）。読めない理由がキーワード引数だけのファイルは、
2026-12-24-helper-methods.md の前が 152 本、今は 89 本。

読めるようになったファイルのうち 33 本は、意味論の対象外で止まる。いちばん多い理由でも4本（引数の形が意味論にない `String#lines`）で、
Spinel モードの桁が負の `Float#round` が3本、ほかは1〜2本ずつに分かれる。Spinel のテストは、1本の中で引数の珍しい形をいくつも試すものが多い。

## 残したもの

読めない理由がキーワード引数だけの 89 本の内訳。

| 形 | 本数 | `Eval.lean` の変更 |
| --- | ---: | --- |
| このファイルのメソッドに渡すもので、呼び出し先かキーが文面から決まらないもの（`**opts` を配列から取り出す、`C.new` のクラスが変数、など） | 28 | 意味論がキーワード引数を持つなら要る |
| `Time.at(t, in:)`・`Time.new(s, in:)` など | 8 | 要る（時差つきの時刻） |
| `sample`・`shuffle` の `random:` | 6 | 要る（乱数の設計から） |
| `pack(f, buffer: s)` | 4 | 要る（バイト列への書き足し） |
| `warn` の `uplevel:`・`**h` | 4 | 要る（呼び出しの位置） |
| `send`・`__send__` に渡すもの | 5 | 要らない |
| `String.new(encoding:)`・`encode(invalid:)`・`encode!(undef:)` | 4 | 要る（encoding の作業で扱う） |
| `raise`・`KeyError.new` の `cause:`・`key:` など | 2 | 形による |
| ほか（1本ずつ。`GC.start(full_mark:)`・`Dir.glob(base:)`・`parameters(lambda:)` など） | 28 | 形による |

1行目の 28 本は [2026-12-24-own-method-keywords.md](2026-12-24-own-method-keywords.md) で対応した。

本数は、`Prism` で呼び出しのメソッド名とキーワードの名前を読んで数えた。

ほかに、読めても意味論の対象外で止まるものがある: 空の区切りの `lines("", chomp: true)`、Spinel モードの桁が負の `Float#round`、
`Rational` の2引数に数でない値を渡す形。Data のメンバーの順と違う `P.new(y: 2, x: 1)` も読まない。

## 確かめ方

- `harness/source_rewrite_check.rb` を引数なしで流し、文面が変わる 5,593 本の前と後を CRuby で動かした。比べられない 227 本を除いて、違ったのは
  `queue_keyword_hash_shapes.rb` だけだった（Struct の知らないキーワードの名前に NUL があると、CRuby のメッセージはその前で切れる）。直した後、
  Struct を使う 965 本のうち書き換わる 358 本を動かし直して、全部同じだった
- `harness/builtin_keyword_check.rb`（`make check` の `builtin-keyword-check`）が、丸め・区切り・変換・Hash を渡す形を混ぜたランダムなプログラムで、
  前後の出力を CRuby で比べる。シード 21〜23 の 3,600 本は全部同じだった
- 同じ作り方のプログラムを、Spinel と意味論の Spinel モードでも比べた。大文字の混じったモードの違いは、これで見つかった
- `tests/programs/` に足した `builtin_keywords.rb`・`clone_keywords.rb`・`bankers_round.rb` で、CRuby・Spinel・意味論の一致を確かめた

試したプログラムで同じに動くことまでで、書き換えの正しさの証明ではない。
