# 引数の残りの形と freeze で止まる条件をさらに狭める（2027-01-01）

Spinel のテストのうち、`*xs`・`**h`・キーワード引数の残り、必須でない引数、StringIO のあるファイルの `freeze` で止まる約60本を中心に、近い形も含めて
129 本を見直した。条件は外さず、正しいと言える形にだけ狭める。読む側だけを直し、`Eval.lean` と定理の主張は変えない。

## 決めたこと

| 形 | 読み方 |
| --- | --- |
| StringIO のあるファイルの `x.freeze` | どの StringIO も、その場で作った String の上にあり、その String を取り出さなければ、凍結した String の上の StringIO はできない。配列などのリテラルだけを凍結するファイルも同じ。ほかは、これまでどおり読まない |
| ファイルを使うプログラムの `x.freeze` | IO と Dir のときだけ対象外で止める関数 `__sr_freezable` を通して、組み込みの freeze を呼ぶ |
| 自分のクラスに定義した `freeze`・`frozen?` | 別の名前のメソッドにして、呼び出しは、そのメソッドを持つ値ならそれを、ほかは組み込みを呼ぶ。`super` は、上のクラスに定義がなければ組み込みの freeze。モジュールや Struct のブロックの中の定義、引数のある定義、名前を実行時に決める呼び出しのあるファイルは読まない |
| `NameError.new(m, name, receiver: o)`・`NoMethodError.new(m, name, args, priv)`・`KeyError.new(m, receiver:, key:)`・`FrozenError.new(m, receiver:)` | 作った例外ごとに、渡した値を表に残す。`raise K.new(…), m` は、文だけを替えた同じ中身の例外 |
| `K.new(*xs, **h)`（Data・Struct） | `*xs` と `**h` のどちらに値があるかを、動かしてから決める。両方にあるとき・多すぎるときの例外の文も CRuby と同じにする |
| `f(a: 1, a: 2, **h)` | `**h` があれば CRuby は左から順に Hash へ入れるので、Hash の合併として読む。`**h` がない形（先に書いた値は評価だけする）は、これまでどおり別に読む |
| ブロックのない `Array.new(*xs)` | 個数を調べてから、`Array.new` のそれぞれの形にする |
| `to_ary` のあるファイルの、`\|a, *r\|`・`\|a, b = 1, *r, z\|` のブロック | 要素に `to_ary` があれば1度だけ呼び、CRuby の順（必須の引数を先に、既定値を左から）で入れる。`rindex`・`find_index`・`count`・`partition` などと、`product`・`zip` のブロックも同じ |
| どこにも渡さない `...` | `*, **` と同じ。`parameters` で引数を調べるファイルは読まない |

効果（main と比べた数）: 見直した 129 本のうち一致 +17 本、読めない → 対象外 3 本、違う値 0 本。
表（docs/coverage/spinel.md）は後でまとめて数え直す。

main に前からあった違う値を3種類直した。

- `File.open(s)` の後に `s << "z"` と書き換えると、`f.path` も変わっていた（CRuby は開いたときの名前を写す）
- `equal?` を書くプログラムで、`raise NameError, "undefined method 'x' for nil"` の `name` が、nil でなく文面の `:x` になっていた。意味論では、
  例外の番号と `name` の印が同じ場所に入り、番号が先に入っていた。印のある例外には番号をつけず、`equal?` は対象外で止める
- 開き直した String や Array を継承して `method_missing` を定義したクラスで、元からあるメソッド（`length` など）も `method_missing` に行っていた

ランダム検査の CRuby の側も1つ直した。`harness/semantics_compare.rb` は、プログラムが自分で書いた `raise NameError, "undefined …"` にも、書き換えが足した
例外と同じ `name` を持たせていたので、`name` の誤りを見つけられなかった。

Spinel のバグの下書きを3件足した（ブロックの `|a = 8, b|` に要素が3つの配列を渡す形、`keyword_init: true` の Struct に `*xs` で Hash を渡す形、
`to_ary` を持つ値を渡すブロックつきの `zip`）。

## 残り（どれも読まないか、対象外で止まる）

1〜3本ずつの形で、手間に比べて伸びないので、ここで区切る。

- `Time.new(*xs, **h)`（`time_ctor_kwsplat` など）、`each_line(chomp: true)` の Enumerator の inspect、ブロックつきの `unpack(offset:)`
- `call(**h, &式)` で `式` の値が決まらない形（`proc_spread_before_block_operand`）
- 自作の each を持つ Enumerable に `|*args|` のブロックを渡す形
- 意味論の変更が要る形: `equal?` のあるファイルで作った NameError の `name`、ASCII-8BIT の String の `scan`、凍結した区切りの `join`、
  書き換えられる String を例外の文にする形、Regexp の `frozen?`

## 検査

- `harness/argument_rest_check.rb`（`make check` の `argument-rest-check`、13 種類）: 狭めた条件の境目の両側を作るランダムなプログラムを、CRuby と意味論で比べる
- `tests/programs/` の `argument_rest_*.rb` 18 本と、`spinel_bug_*.rb` 3 本
- `make changed-programs` と、種を変えた `harness/rewrite_mix_check.rb`
