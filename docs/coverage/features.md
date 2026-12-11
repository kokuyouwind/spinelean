# spinelean の対応状況: 文法要素とクラス・メソッド

`harness/feature_coverage.rb --update` の生成物（手で編集しない）。Spinel: spinel 2026.10.25 (2814693f6) [gcc 13.3.0 (cc)]。CRuby: 4.0.4。

割合 = 意味論の出力が CRuby と一致した試し書き ÷ Spinel の出力が CRuby と一致した試し書き。文法要素は Spinel の README「Supported Ruby Features」の項目（tests/feature_probes/）、メソッドは Spinel の src/builtin_arity.inc の各クラスの分で、1 メソッドにつき書き方を最大 3 通り自動で作った。🟢 済・🟡 一部・🔴 未・⚪ Spinel で動かない、または CRuby で動く書き方を作れなかった（割合に入れない）。File・Dir は試し書きがファイルを書き換えるので入れていない。プログラム単位の数は [spinel.md](spinel.md)・[bootstrap.md](bootstrap.md)。

| | 割合 | | 🟢 | 🟡 | 🔴 | ⚪ |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| 文法要素 | 68.6% | `███████░░░` | 59 | 0 | 25 | 2 |
| クラスとメソッド | 23.8% | `██░░░░░░░░` | 254 | 34 | 875 | 235 |

## 文法要素

| | 割合 | | 🟢 | 🟡 | 🔴 | ⚪ |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| 基本 | 100.0% | `██████████` | 9 | 0 | 0 | 0 |
| 制御 | 83.3% | `████████░░` | 10 | 0 | 2 | 0 |
| ブロック | 85.7% | `█████████░` | 6 | 0 | 1 | 0 |
| ブロックのメソッド | 100.0% | `██████████` | 13 | 0 | 0 | 0 |
| 例外 | 100.0% | `██████████` | 4 | 0 | 0 | 0 |
| 型 | 41.7% | `████░░░░░░` | 10 | 0 | 14 | 1 |
| 表示 | 50.0% | `█████░░░░░` | 1 | 0 | 1 | 0 |
| グローバル変数 | 100.0% | `██████████` | 1 | 0 | 0 | 0 |
| 文字列 | 50.0% | `█████░░░░░` | 2 | 0 | 2 | 0 |
| 正規表現 | 0.0% | `░░░░░░░░░░` | 0 | 0 | 1 | 0 |
| 入出力 | 42.9% | `████░░░░░░` | 3 | 0 | 4 | 0 |
| FFI | — | `░░░░░░░░░░` | 0 | 0 | 0 | 1 |

<details><summary><b>基本</b> 100.0% <code>██████████</code></summary>

| 項目 | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| クラスとインスタンス変数 | 🟢 済 | 1 / 1 |  |
| 継承 | 🟢 済 | 1 / 1 |  |
| super | 🟢 済 | 1 / 1 |  |
| include（mixin） | 🟢 済 | 1 / 1 |  |
| attr_accessor | 🟢 済 | 1 / 1 |  |
| Struct.new | 🟢 済 | 1 / 1 |  |
| alias | 🟢 済 | 1 / 1 |  |
| モジュールの定数（M::K） | 🟢 済 | 1 / 1 |  |
| 組み込みクラスを開く | 🟢 済 | 1 / 1 |  |

</details>

<details><summary><b>制御</b> 83.3% <code>████████░░</code></summary>

| 項目 | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| if / elsif / else | 🟢 済 | 1 / 1 |  |
| unless | 🟢 済 | 1 / 1 |  |
| case / when | 🟢 済 | 1 / 1 |  |
| case / in（パターンマッチ） | 🔴 未 | 0 / 1 | Prism::CaseMatchNode |
| while | 🟢 済 | 1 / 1 |  |
| until | 🟢 済 | 1 / 1 |  |
| loop | 🟢 済 | 1 / 1 |  |
| for .. in | 🟢 済 | 1 / 1 |  |
| break / next | 🟢 済 | 1 / 1 |  |
| return | 🟢 済 | 1 / 1 |  |
| catch / throw | 🔴 未 | 0 / 1 | `catch` はこのファイルで定義したメソッドではないので、ブロックを渡せません |
| &.（safe navigation） | 🟢 済 | 1 / 1 |  |

</details>

<details><summary><b>ブロック</b> 85.7% <code>█████████░</code></summary>

| 項目 | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| yield | 🟢 済 | 1 / 1 |  |
| block_given? | 🟢 済 | 1 / 1 |  |
| &block | 🟢 済 | 1 / 1 |  |
| proc {} | 🟢 済 | 1 / 1 |  |
| Proc.new | 🟢 済 | 1 / 1 |  |
| lambda -> | 🟢 済 | 1 / 1 |  |
| method(:name) | 🔴 未 | 0 / 1 | Kernel のメソッド `method` は spinelean の Ruby にありません |

</details>

<details><summary><b>ブロックのメソッド</b> 100.0% <code>██████████</code></summary>

| 項目 | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| each | 🟢 済 | 1 / 1 |  |
| each_with_index | 🟢 済 | 1 / 1 |  |
| map | 🟢 済 | 1 / 1 |  |
| select | 🟢 済 | 1 / 1 |  |
| reject | 🟢 済 | 1 / 1 |  |
| reduce | 🟢 済 | 1 / 1 |  |
| sort_by | 🟢 済 | 1 / 1 |  |
| any? | 🟢 済 | 1 / 1 |  |
| all? | 🟢 済 | 1 / 1 |  |
| none? | 🟢 済 | 1 / 1 |  |
| times | 🟢 済 | 1 / 1 |  |
| upto | 🟢 済 | 1 / 1 |  |
| downto | 🟢 済 | 1 / 1 |  |

</details>

<details><summary><b>例外</b> 100.0% <code>██████████</code></summary>

| 項目 | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| begin / rescue / ensure | 🟢 済 | 1 / 1 |  |
| retry | 🟢 済 | 1 / 1 |  |
| raise | 🟢 済 | 1 / 1 |  |
| 独自の例外クラス | 🟢 済 | 1 / 1 |  |

</details>

<details><summary><b>型</b> 41.7% <code>████░░░░░░</code></summary>

| 項目 | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| Integer | 🟢 済 | 1 / 1 |  |
| Float | 🟢 済 | 1 / 1 |  |
| String（変更しない） | 🟢 済 | 1 / 1 |  |
| String（変更する <<） | 🟢 済 | 1 / 1 |  |
| Symbol | 🟢 済 | 1 / 1 |  |
| Array | 🟢 済 | 1 / 1 |  |
| Hash | 🟢 済 | 1 / 1 |  |
| Range | 🟢 済 | 1 / 1 |  |
| Enumerator | 🟢 済 | 1 / 1 |  |
| Bigint（自動の多倍長） | 🔴 未 | 0 / 1 | 組み込みメソッド `**` は spinelean の Ruby にありません |
| nil になりうるオブジェクト（連結リストなど） | 🟢 済 | 1 / 1 |  |
| Time | 🔴 未 | 0 / 1 | constant method Time.now |
| StringIO | 🔴 未 | 0 / 1 | Kernel のメソッド `require` は spinelean の Ruby にありません |
| File | 🔴 未 | 0 / 1 | constant method File.write |
| Regexp | 🔴 未 | 0 / 1 | Prism::RegularExpressionNode |
| MatchData | 🔴 未 | 0 / 1 | Prism::RegularExpressionNode |
| Complex | 🔴 未 | 0 / 1 | Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| Rational | 🔴 未 | 0 / 1 | Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| Set | 🔴 未 | 0 / 1 | Kernel のメソッド `require` は spinelean の Ruby にありません |
| Fiber | 🔴 未 | 0 / 1 | block on a constant |
| Thread | 🔴 未 | 0 / 1 | block on a constant |
| Mutex | 🔴 未 | 0 / 1 | Mutex.new on a built-in class |
| Queue / SizedQueue | 🔴 未 | 0 / 1 | Queue.new on a built-in class |
| ConditionVariable | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| Marshal | 🔴 未 | 0 / 1 | constant method Marshal.dump |

</details>

<details><summary><b>表示</b> 50.0% <code>█████░░░░░</code></summary>

| 項目 | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| p・inspect（数・文字列・配列・Hash など） | 🟢 済 | 1 / 1 |  |
| ユーザーのクラスの inspect | 🔴 未 | 0 / 1 | 意味論の対象外 |

</details>

<details><summary><b>グローバル変数</b> 100.0% <code>██████████</code></summary>

| 項目 | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| $name | 🟢 済 | 1 / 1 |  |

</details>

<details><summary><b>文字列</b> 50.0% <code>█████░░░░░</code></summary>

| 項目 | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| 式展開 | 🟢 済 | 1 / 1 |  |
| split | 🟢 済 | 1 / 1 |  |
| tr | 🔴 未 | 0 / 1 | 組み込みメソッド `tr` は spinelean の Ruby にありません |
| ljust / rjust / center | 🔴 未 | 0 / 1 | 組み込みメソッド `ljust` は spinelean の Ruby にありません |

</details>

<details><summary><b>正規表現</b> 0.0% <code>░░░░░░░░░░</code></summary>

| 項目 | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| =~・$1・gsub・sub・scan・split(/re/) | 🔴 未 | 0 / 3 | Prism::RegularExpressionNode |

</details>

<details><summary><b>入出力</b> 42.9% <code>████░░░░░░</code></summary>

| 項目 | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| puts | 🟢 済 | 1 / 1 |  |
| print | 🟢 済 | 1 / 1 |  |
| printf | 🟢 済 | 1 / 1 |  |
| gets | 🔴 未 | 0 / 1 | Kernel のメソッド `gets` は spinelean の Ruby にありません |
| ARGV | 🔴 未 | 0 / 1 | constant method ARGV.size |
| ENV[] | 🔴 未 | 0 / 1 | constant method ENV.[] |
| system・バッククォート | 🔴 未 | 0 / 1 | Kernel のメソッド `system` は spinelean の Ruby にありません |

</details>

<details><summary><b>FFI</b> — <code>░░░░░░░░░░</code></summary>

| 項目 | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| ffi_func など | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |

</details>

## クラスとメソッド

| | 割合 | | 🟢 | 🟡 | 🔴 | ⚪ |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| Integer | 30.5% | `███░░░░░░░` | 24 | 1 | 61 | 6 |
| Float | 27.9% | `███░░░░░░░` | 15 | 4 | 44 | 4 |
| String | 21.9% | `██░░░░░░░░` | 31 | 3 | 92 | 13 |
| Symbol | 31.4% | `███░░░░░░░` | 11 | 0 | 22 | 2 |
| Array | 45.9% | `█████░░░░░` | 52 | 9 | 59 | 18 |
| Hash | 27.5% | `███░░░░░░░` | 28 | 6 | 71 | 16 |
| Range | 69.4% | `███████░░░` | 42 | 7 | 14 | 12 |
| NilClass | 12.5% | `█░░░░░░░░░` | 2 | 0 | 13 | 1 |
| TrueClass | 33.3% | `███░░░░░░░` | 2 | 0 | 4 | 1 |
| Proc | 25.0% | `███░░░░░░░` | 2 | 0 | 8 | 7 |
| Kernel | 43.8% | `████░░░░░░` | 2 | 1 | 6 | 0 |
| Enumerator | 75.7% | `████████░░` | 43 | 3 | 10 | 14 |
| Struct | 0.0% | `░░░░░░░░░░` | 0 | 0 | 62 | 11 |
| Exception | 0.0% | `░░░░░░░░░░` | 0 | 0 | 8 | 3 |
| Regexp | 0.0% | `░░░░░░░░░░` | 0 | 0 | 16 | 1 |
| MatchData | 0.0% | `░░░░░░░░░░` | 0 | 0 | 24 | 1 |
| Complex | 0.0% | `░░░░░░░░░░` | 0 | 0 | 33 | 10 |
| Rational | 0.0% | `░░░░░░░░░░` | 0 | 0 | 57 | 5 |
| Set | 0.0% | `░░░░░░░░░░` | 0 | 0 | 98 | 11 |
| Time | 0.0% | `░░░░░░░░░░` | 0 | 0 | 61 | 8 |
| StringIO | 0.0% | `░░░░░░░░░░` | 0 | 0 | 71 | 37 |
| Math | 0.0% | `░░░░░░░░░░` | 0 | 0 | 23 | 3 |
| Marshal | 0.0% | `░░░░░░░░░░` | 0 | 0 | 2 | 0 |
| Mutex | 0.0% | `░░░░░░░░░░` | 0 | 0 | 4 | 3 |
| Queue | 0.0% | `░░░░░░░░░░` | 0 | 0 | 2 | 12 |
| ConditionVariable | — | `░░░░░░░░░░` | 0 | 0 | 0 | 4 |
| Fiber | 0.0% | `░░░░░░░░░░` | 0 | 0 | 2 | 8 |
| Thread | 0.0% | `░░░░░░░░░░` | 0 | 0 | 8 | 24 |

<details><summary><b>Integer</b> 30.5% <code>███░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `%` | 🟢 済 | 1 / 1 |  |
| `&` | 🔴 未 | 0 / 1 | `p(x & 5)` 組み込みメソッド `&` は spinelean の Ruby にありません |
| `*` | 🟢 済 | 1 / 1 |  |
| `**` | 🔴 未 | 0 / 1 | `p(x ** 5)` 組み込みメソッド `**` は spinelean の Ruby にありません |
| `+` | 🟢 済 | 1 / 1 |  |
| `-` | 🟢 済 | 1 / 1 |  |
| `-@` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `/` | 🟢 済 | 1 / 1 |  |
| `<` | 🟢 済 | 1 / 1 |  |
| `<<` | 🔴 未 | 0 / 1 | `p(x << 5)` 意味論の対象外 |
| `<=` | 🟢 済 | 1 / 1 |  |
| `<=>` | 🟢 済 | 1 / 1 |  |
| `==` | 🟢 済 | 1 / 1 |  |
| `===` | 🔴 未 | 0 / 1 | `p(x === 5)` 意味論の対象外 |
| `>` | 🟢 済 | 1 / 1 |  |
| `>=` | 🟢 済 | 1 / 1 |  |
| `>>` | 🔴 未 | 0 / 1 | `p(x >> 5)` 組み込みメソッド `>>` は spinelean の Ruby にありません |
| `[]` | 🔴 未 | 0 / 2 | `p(x[5])` 意味論の対象外 |
| `^` | 🔴 未 | 0 / 1 | `p(x ^ 5)` 組み込みメソッド `^` は spinelean の Ruby にありません |
| `abs` | 🟢 済 | 1 / 1 |  |
| `allbits?` | 🔴 未 | 0 / 1 | `p(x.allbits?(5))` 組み込みメソッド `allbits?` は spinelean の Ruby にありません |
| `anybits?` | 🔴 未 | 0 / 1 | `p(x.anybits?(5))` 組み込みメソッド `anybits?` は spinelean の Ruby にありません |
| `bit_length` | 🔴 未 | 0 / 1 | `p(x.bit_length)` 組み込みメソッド `bit_length` は spinelean の Ruby にありません |
| `ceil` | 🟢 済 | 2 / 2 |  |
| `ceildiv` | 🔴 未 | 0 / 1 | `p(x.ceildiv(5))` 組み込みメソッド `ceildiv` は spinelean の Ruby にありません |
| `chr` | 🟢 済 | 1 / 1 |  |
| `coerce` | 🔴 未 | 0 / 1 | `p(x.coerce(5))` 組み込みメソッド `coerce` は spinelean の Ruby にありません |
| `denominator` | 🔴 未 | 0 / 1 | `p(x.denominator)` 組み込みメソッド `denominator` は spinelean の Ruby にありません |
| `digits` | 🔴 未 | 0 / 2 | `p(x.digits)` 組み込みメソッド `digits` は spinelean の Ruby にありません |
| `div` | 🔴 未 | 0 / 1 | `p(x.div(5))` 組み込みメソッド `div` は spinelean の Ruby にありません |
| `divmod` | 🔴 未 | 0 / 1 | `p(x.divmod(5))` 組み込みメソッド `divmod` は spinelean の Ruby にありません |
| `downto` | 🟢 済 | 1 / 1 |  |
| `even?` | 🟢 済 | 1 / 1 |  |
| `fdiv` | 🔴 未 | 0 / 1 | `p(x.fdiv(5))` 組み込みメソッド `fdiv` は spinelean の Ruby にありません |
| `floor` | 🟢 済 | 2 / 2 |  |
| `gcd` | 🔴 未 | 0 / 1 | `p(x.gcd(5))` 組み込みメソッド `gcd` は spinelean の Ruby にありません |
| `gcdlcm` | 🔴 未 | 0 / 1 | `p(x.gcdlcm(5))` 組み込みメソッド `gcdlcm` は spinelean の Ruby にありません |
| `inspect` | 🟢 済 | 1 / 1 |  |
| `integer?` | 🔴 未 | 0 / 1 | `p(x.integer?)` 組み込みメソッド `integer?` は spinelean の Ruby にありません |
| `lcm` | 🔴 未 | 0 / 1 | `p(x.lcm(5))` 組み込みメソッド `lcm` は spinelean の Ruby にありません |
| `magnitude` | 🔴 未 | 0 / 1 | `p(x.magnitude)` 組み込みメソッド `magnitude` は spinelean の Ruby にありません |
| `modulo` | 🔴 未 | 0 / 1 | `p(x.modulo(5))` 組み込みメソッド `modulo` は spinelean の Ruby にありません |
| `next` | 🔴 未 | 0 / 1 | `p(x.next)` 意味論の対象外 |
| `nobits?` | 🔴 未 | 0 / 1 | `p(x.nobits?(5))` 組み込みメソッド `nobits?` は spinelean の Ruby にありません |
| `numerator` | 🔴 未 | 0 / 1 | `p(x.numerator)` 組み込みメソッド `numerator` は spinelean の Ruby にありません |
| `odd?` | 🟢 済 | 1 / 1 |  |
| `ord` | 🔴 未 | 0 / 1 | `p(x.ord)` 意味論の対象外 |
| `pow` | 🔴 未 | 0 / 2 | `p(x.pow(5))` 組み込みメソッド `pow` は spinelean の Ruby にありません |
| `pred` | 🔴 未 | 0 / 1 | `p(x.pred)` 組み込みメソッド `pred` は spinelean の Ruby にありません |
| `rationalize` | 🔴 未 | 0 / 2 | `p(x.rationalize)` 組み込みメソッド `rationalize` は spinelean の Ruby にありません |
| `remainder` | 🔴 未 | 0 / 1 | `p(x.remainder(5))` 組み込みメソッド `remainder` は spinelean の Ruby にありません |
| `round` | 🟢 済 | 2 / 2 |  |
| `size` | 🔴 未 | 0 / 1 | `p(x.size)` 意味論の対象外 |
| `succ` | 🔴 未 | 0 / 1 | `p(x.succ)` 意味論の対象外 |
| `times` | 🟢 済 | 1 / 1 |  |
| `to_f` | 🟢 済 | 1 / 1 |  |
| `to_i` | 🔴 未 | 0 / 1 | `p(x.to_i)` 意味論の対象外 |
| `to_int` | 🔴 未 | 0 / 1 | `p(x.to_int)` 組み込みメソッド `to_int` は spinelean の Ruby にありません |
| `to_r` | 🔴 未 | 0 / 1 | `p(x.to_r)` 組み込みメソッド `to_r` は spinelean の Ruby にありません |
| `to_s` | 🟡 一部 | 1 / 2 | `p(x.to_s(5))` 意味論の対象外 |
| `truncate` | 🟢 済 | 2 / 2 |  |
| `upto` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `zero?` | 🟢 済 | 1 / 1 |  |
| `\|` | 🔴 未 | 0 / 1 | `p(x \| 5)` 組み込みメソッド `\|` は spinelean の Ruby にありません |
| `~` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `+@` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `abs2` | 🔴 未 | 0 / 1 | `p(x.abs2)` 組み込みメソッド `abs2` は spinelean の Ruby にありません |
| `angle` | 🔴 未 | 0 / 1 | `p(x.angle)` 組み込みメソッド `angle` は spinelean の Ruby にありません |
| `arg` | 🔴 未 | 0 / 1 | `p(x.arg)` 組み込みメソッド `arg` は spinelean の Ruby にありません |
| `between?` | 🔴 未 | 0 / 1 | `p(x.between?(5, 2))` 組み込みメソッド `between?` は spinelean の Ruby にありません |
| `clamp` | 🔴 未 | 0 / 1 | `p(x.clamp(2.5, 5))` 組み込みメソッド `clamp` は spinelean の Ruby にありません |
| `conj` | 🔴 未 | 0 / 1 | `p(x.conj)` 組み込みメソッド `conj` は spinelean の Ruby にありません |
| `conjugate` | 🔴 未 | 0 / 1 | `p(x.conjugate)` 組み込みメソッド `conjugate` は spinelean の Ruby にありません |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?(5))` 組み込みメソッド `eql?` は spinelean の Ruby にありません |
| `finite?` | 🔴 未 | 0 / 1 | `p(x.finite?)` 組み込みメソッド `finite?` は spinelean の Ruby にありません |
| `i` | 🔴 未 | 0 / 1 | `p(x.i)` 組み込みメソッド `i` は spinelean の Ruby にありません |
| `imag` | 🔴 未 | 0 / 1 | `p(x.imag)` 組み込みメソッド `imag` は spinelean の Ruby にありません |
| `imaginary` | 🔴 未 | 0 / 1 | `p(x.imaginary)` 組み込みメソッド `imaginary` は spinelean の Ruby にありません |
| `infinite?` | 🔴 未 | 0 / 1 | `p(x.infinite?)` 組み込みメソッド `infinite?` は spinelean の Ruby にありません |
| `negative?` | 🔴 未 | 0 / 1 | `p(x.negative?)` 組み込みメソッド `negative?` は spinelean の Ruby にありません |
| `nonzero?` | 🔴 未 | 0 / 1 | `p(x.nonzero?)` 組み込みメソッド `nonzero?` は spinelean の Ruby にありません |
| `phase` | 🔴 未 | 0 / 1 | `p(x.phase)` 組み込みメソッド `phase` は spinelean の Ruby にありません |
| `polar` | 🔴 未 | 0 / 1 | `p(x.polar)` 組み込みメソッド `polar` は spinelean の Ruby にありません |
| `positive?` | 🔴 未 | 0 / 1 | `p(x.positive?)` 組み込みメソッド `positive?` は spinelean の Ruby にありません |
| `quo` | 🔴 未 | 0 / 1 | `p(x.quo(5))` 組み込みメソッド `quo` は spinelean の Ruby にありません |
| `real` | 🔴 未 | 0 / 1 | `p(x.real)` 組み込みメソッド `real` は spinelean の Ruby にありません |
| `real?` | 🔴 未 | 0 / 1 | `p(x.real?)` 組み込みメソッド `real?` は spinelean の Ruby にありません |
| `rect` | 🔴 未 | 0 / 1 | `p(x.rect)` 組み込みメソッド `rect` は spinelean の Ruby にありません |
| `rectangular` | 🔴 未 | 0 / 1 | `p(x.rectangular)` 組み込みメソッド `rectangular` は spinelean の Ruby にありません |
| `step` | ⚪ Spinel で動かず | 0 / 0 | `p(x.step)` Spinel: 出力が CRuby と違う |
| `to_c` | 🔴 未 | 0 / 1 | `p(x.to_c)` 組み込みメソッド `to_c` は spinelean の Ruby にありません |
| `to_json` | ⚪ 数えられず | 0 / 0 | `p(x.to_json)` CRuby 単体では例外になった |

</details>

<details><summary><b>Float</b> 27.9% <code>███░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `%` | 🟢 済 | 1 / 1 |  |
| `*` | 🟢 済 | 1 / 1 |  |
| `**` | 🔴 未 | 0 / 1 | `p(x ** 1.5)` 組み込みメソッド `**` は spinelean の Ruby にありません |
| `+` | 🟢 済 | 1 / 1 |  |
| `-` | 🟢 済 | 1 / 1 |  |
| `-@` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `/` | 🟢 済 | 1 / 1 |  |
| `<` | 🟢 済 | 1 / 1 |  |
| `<=` | 🟢 済 | 1 / 1 |  |
| `<=>` | 🟢 済 | 1 / 1 |  |
| `==` | 🟢 済 | 1 / 1 |  |
| `===` | 🔴 未 | 0 / 1 | `p(x === 1.5)` 意味論の対象外 |
| `>` | 🟢 済 | 1 / 1 |  |
| `>=` | 🟢 済 | 1 / 1 |  |
| `abs` | 🔴 未 | 0 / 1 | `p(x.abs)` 意味論の対象外 |
| `angle` | 🔴 未 | 0 / 1 | `p(x.angle)` 組み込みメソッド `angle` は spinelean の Ruby にありません |
| `arg` | 🔴 未 | 0 / 1 | `p(x.arg)` 組み込みメソッド `arg` は spinelean の Ruby にありません |
| `ceil` | 🟡 一部 | 1 / 2 | `p(x.ceil(1.5))` 意味論の対象外 |
| `coerce` | 🔴 未 | 0 / 1 | `p(x.coerce(1.5))` 組み込みメソッド `coerce` は spinelean の Ruby にありません |
| `denominator` | 🔴 未 | 0 / 1 | `p(x.denominator)` 組み込みメソッド `denominator` は spinelean の Ruby にありません |
| `divmod` | 🔴 未 | 0 / 1 | `p(x.divmod(1.5))` 組み込みメソッド `divmod` は spinelean の Ruby にありません |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?(1.5))` 組み込みメソッド `eql?` は spinelean の Ruby にありません |
| `fdiv` | 🔴 未 | 0 / 1 | `p(x.fdiv(1.5))` 組み込みメソッド `fdiv` は spinelean の Ruby にありません |
| `finite?` | 🔴 未 | 0 / 1 | `p(x.finite?)` 組み込みメソッド `finite?` は spinelean の Ruby にありません |
| `floor` | 🟡 一部 | 1 / 2 | `p(x.floor(1.5))` 意味論の対象外 |
| `infinite?` | 🔴 未 | 0 / 1 | `p(x.infinite?)` 組み込みメソッド `infinite?` は spinelean の Ruby にありません |
| `inspect` | 🟢 済 | 1 / 1 |  |
| `magnitude` | 🔴 未 | 0 / 1 | `p(x.magnitude)` 組み込みメソッド `magnitude` は spinelean の Ruby にありません |
| `modulo` | 🔴 未 | 0 / 1 | `p(x.modulo(1.5))` 組み込みメソッド `modulo` は spinelean の Ruby にありません |
| `nan?` | 🔴 未 | 0 / 1 | `p(x.nan?)` 組み込みメソッド `nan?` は spinelean の Ruby にありません |
| `negative?` | 🔴 未 | 0 / 1 | `p(x.negative?)` 組み込みメソッド `negative?` は spinelean の Ruby にありません |
| `next_float` | 🔴 未 | 0 / 1 | `p(x.next_float)` 組み込みメソッド `next_float` は spinelean の Ruby にありません |
| `numerator` | 🔴 未 | 0 / 1 | `p(x.numerator)` 組み込みメソッド `numerator` は spinelean の Ruby にありません |
| `phase` | 🔴 未 | 0 / 1 | `p(x.phase)` 組み込みメソッド `phase` は spinelean の Ruby にありません |
| `positive?` | 🔴 未 | 0 / 1 | `p(x.positive?)` 組み込みメソッド `positive?` は spinelean の Ruby にありません |
| `prev_float` | 🔴 未 | 0 / 1 | `p(x.prev_float)` 組み込みメソッド `prev_float` は spinelean の Ruby にありません |
| `quo` | 🔴 未 | 0 / 1 | `p(x.quo(1.5))` 組み込みメソッド `quo` は spinelean の Ruby にありません |
| `rationalize` | 🔴 未 | 0 / 2 | `p(x.rationalize)` 組み込みメソッド `rationalize` は spinelean の Ruby にありません |
| `round` | 🟡 一部 | 1 / 2 | `p(x.round(1.5))` 意味論の対象外 |
| `to_f` | 🟢 済 | 1 / 1 |  |
| `to_i` | 🟢 済 | 1 / 1 |  |
| `to_int` | 🔴 未 | 0 / 1 | `p(x.to_int)` 組み込みメソッド `to_int` は spinelean の Ruby にありません |
| `to_r` | 🔴 未 | 0 / 1 | `p(x.to_r)` 組み込みメソッド `to_r` は spinelean の Ruby にありません |
| `to_s` | 🟢 済 | 1 / 1 |  |
| `truncate` | 🟡 一部 | 1 / 2 | `p(x.truncate(1.5))` 意味論の対象外 |
| `zero?` | 🔴 未 | 0 / 1 | `p(x.zero?)` 意味論の対象外 |
| `+@` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `abs2` | 🔴 未 | 0 / 1 | `p(x.abs2)` 組み込みメソッド `abs2` は spinelean の Ruby にありません |
| `between?` | 🔴 未 | 0 / 1 | `p(x.between?(1.5, 4.0))` 組み込みメソッド `between?` は spinelean の Ruby にありません |
| `clamp` | 🔴 未 | 0 / 1 | `p(x.clamp(1.5, 4.0))` 組み込みメソッド `clamp` は spinelean の Ruby にありません |
| `conj` | 🔴 未 | 0 / 1 | `p(x.conj)` 組み込みメソッド `conj` は spinelean の Ruby にありません |
| `conjugate` | 🔴 未 | 0 / 1 | `p(x.conjugate)` 組み込みメソッド `conjugate` は spinelean の Ruby にありません |
| `div` | 🔴 未 | 0 / 1 | `p(x.div(1.5))` 組み込みメソッド `div` は spinelean の Ruby にありません |
| `i` | 🔴 未 | 0 / 1 | `p(x.i)` 組み込みメソッド `i` は spinelean の Ruby にありません |
| `imag` | 🔴 未 | 0 / 1 | `p(x.imag)` 組み込みメソッド `imag` は spinelean の Ruby にありません |
| `imaginary` | 🔴 未 | 0 / 1 | `p(x.imaginary)` 組み込みメソッド `imaginary` は spinelean の Ruby にありません |
| `integer?` | 🔴 未 | 0 / 1 | `p(x.integer?)` 組み込みメソッド `integer?` は spinelean の Ruby にありません |
| `nonzero?` | 🔴 未 | 0 / 1 | `p(x.nonzero?)` 組み込みメソッド `nonzero?` は spinelean の Ruby にありません |
| `polar` | 🔴 未 | 0 / 1 | `p(x.polar)` 組み込みメソッド `polar` は spinelean の Ruby にありません |
| `real` | 🔴 未 | 0 / 1 | `p(x.real)` 組み込みメソッド `real` は spinelean の Ruby にありません |
| `real?` | 🔴 未 | 0 / 1 | `p(x.real?)` 組み込みメソッド `real?` は spinelean の Ruby にありません |
| `rect` | 🔴 未 | 0 / 1 | `p(x.rect)` 組み込みメソッド `rect` は spinelean の Ruby にありません |
| `rectangular` | 🔴 未 | 0 / 1 | `p(x.rectangular)` 組み込みメソッド `rectangular` は spinelean の Ruby にありません |
| `remainder` | 🔴 未 | 0 / 1 | `p(x.remainder(1.5))` 組み込みメソッド `remainder` は spinelean の Ruby にありません |
| `step` | ⚪ Spinel で動かず | 0 / 0 | `p(x.step)` Spinel: 出力が CRuby と違う |
| `to_c` | 🔴 未 | 0 / 1 | `p(x.to_c)` 組み込みメソッド `to_c` は spinelean の Ruby にありません |
| `to_json` | ⚪ 数えられず | 0 / 0 | `p(x.to_json)` CRuby 単体では例外になった |

</details>

<details><summary><b>String</b> 21.9% <code>██░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `%` | 🟢 済 | 1 / 1 |  |
| `*` | 🟢 済 | 1 / 1 |  |
| `+` | 🟢 済 | 1 / 1 |  |
| `+@` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `-@` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `<<` | 🟢 済 | 1 / 1 |  |
| `<=>` | 🟢 済 | 1 / 1 |  |
| `==` | 🟢 済 | 1 / 1 |  |
| `===` | 🔴 未 | 0 / 1 | `p(x === "l")` 意味論の対象外 |
| `=~` | 🔴 未 | 0 / 1 | `p(x =~ /l/)` Prism::RegularExpressionNode |
| `[]` | 🔴 未 | 0 / 1 | `p(x["l"])` 意味論の対象外 |
| `[]=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `append_as_bytes` | 🔴 未 | 0 / 3 | `p(x.append_as_bytes)` 組み込みメソッド `append_as_bytes` は spinelean の Ruby にありません |
| `ascii_only?` | 🔴 未 | 0 / 1 | `p(x.ascii_only?)` 組み込みメソッド `ascii_only?` は spinelean の Ruby にありません |
| `b` | 🔴 未 | 0 / 1 | `p(x.b)` 組み込みメソッド `b` は spinelean の Ruby にありません |
| `byteindex` | 🔴 未 | 0 / 1 | `p(x.byteindex("l"))` 組み込みメソッド `byteindex` は spinelean の Ruby にありません |
| `byterindex` | 🔴 未 | 0 / 1 | `p(x.byterindex("l"))` 組み込みメソッド `byterindex` は spinelean の Ruby にありません |
| `bytes` | 🔴 未 | 0 / 2 | `p(x.bytes)` 組み込みメソッド `bytes` は spinelean の Ruby にありません |
| `bytesize` | 🔴 未 | 0 / 1 | `p(x.bytesize)` 組み込みメソッド `bytesize` は spinelean の Ruby にありません |
| `byteslice` | 🔴 未 | 0 / 1 | `p(x.byteslice(2))` 組み込みメソッド `byteslice` は spinelean の Ruby にありません |
| `bytesplice` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `capitalize` | 🔴 未 | 0 / 1 | `p(x.capitalize)` 組み込みメソッド `capitalize` は spinelean の Ruby にありません |
| `capitalize!` | 🔴 未 | 0 / 1 | `p(x.capitalize!)` 組み込みメソッド `capitalize!` は spinelean の Ruby にありません |
| `casecmp` | 🔴 未 | 0 / 1 | `p(x.casecmp("l"))` 組み込みメソッド `casecmp` は spinelean の Ruby にありません |
| `casecmp?` | 🔴 未 | 0 / 1 | `p(x.casecmp?("l"))` 組み込みメソッド `casecmp?` は spinelean の Ruby にありません |
| `center` | 🔴 未 | 0 / 2 | `p(x.center(2))` 組み込みメソッド `center` は spinelean の Ruby にありません |
| `chars` | 🟡 一部 | 1 / 2 | `p(x.chars { \|v\| v })` ブロックつきの `chars` は spinelean の Ruby にありません |
| `chomp` | 🔴 未 | 0 / 2 | `p(x.chomp)` 組み込みメソッド `chomp` は spinelean の Ruby にありません |
| `chomp!` | 🔴 未 | 0 / 2 | `p(x.chomp!)` 組み込みメソッド `chomp!` は spinelean の Ruby にありません |
| `chop` | 🔴 未 | 0 / 1 | `p(x.chop)` 組み込みメソッド `chop` は spinelean の Ruby にありません |
| `chop!` | 🔴 未 | 0 / 1 | `p(x.chop!)` 組み込みメソッド `chop!` は spinelean の Ruby にありません |
| `chr` | 🔴 未 | 0 / 1 | `p(x.chr)` 意味論の対象外 |
| `clear` | 🟢 済 | 1 / 1 |  |
| `codepoints` | 🔴 未 | 0 / 2 | `p(x.codepoints)` 組み込みメソッド `codepoints` は spinelean の Ruby にありません |
| `concat` | 🟢 済 | 3 / 3 |  |
| `count` | 🔴 未 | 0 / 2 | `p(x.count("l"))` 意味論の対象外 |
| `crypt` | 🔴 未 | 0 / 1 | `p(x.crypt("lo"))` 組み込みメソッド `crypt` は spinelean の Ruby にありません |
| `dedup` | 🔴 未 | 0 / 1 | `p(x.dedup)` 組み込みメソッド `dedup` は spinelean の Ruby にありません |
| `delete` | 🔴 未 | 0 / 2 | `p(x.delete("l"))` 意味論の対象外 |
| `delete!` | 🔴 未 | 0 / 2 | `p(x.delete!("l"))` 組み込みメソッド `delete!` は spinelean の Ruby にありません |
| `delete_prefix` | 🔴 未 | 0 / 1 | `p(x.delete_prefix("l"))` 組み込みメソッド `delete_prefix` は spinelean の Ruby にありません |
| `delete_prefix!` | 🔴 未 | 0 / 1 | `p(x.delete_prefix!("l"))` 組み込みメソッド `delete_prefix!` は spinelean の Ruby にありません |
| `delete_suffix` | 🔴 未 | 0 / 1 | `p(x.delete_suffix("l"))` 組み込みメソッド `delete_suffix` は spinelean の Ruby にありません |
| `delete_suffix!` | 🔴 未 | 0 / 1 | `p(x.delete_suffix!("l"))` 組み込みメソッド `delete_suffix!` は spinelean の Ruby にありません |
| `downcase` | 🟢 済 | 1 / 1 |  |
| `downcase!` | 🟢 済 | 1 / 1 |  |
| `dump` | 🔴 未 | 0 / 1 | `p(x.dump)` 組み込みメソッド `dump` は spinelean の Ruby にありません |
| `each_byte` | 🔴 未 | 0 / 1 | `p(x.each_byte { \|v\| v })` ブロックつきの `each_byte` は spinelean の Ruby にありません |
| `each_char` | 🟢 済 | 1 / 1 |  |
| `each_codepoint` | 🔴 未 | 0 / 1 | `p(x.each_codepoint { \|v\| v })` ブロックつきの `each_codepoint` は spinelean の Ruby にありません |
| `each_grapheme_cluster` | 🔴 未 | 0 / 1 | `p(x.each_grapheme_cluster { \|v\| v })` ブロックつきの `each_grapheme_cluster` は spinelean の Ruby にありません |
| `each_line` | 🔴 未 | 0 / 1 | `p(x.each_line { \|v\| v })` ブロックつきの `each_line` は spinelean の Ruby にありません |
| `empty?` | 🟢 済 | 1 / 1 |  |
| `encode` | 🔴 未 | 0 / 1 | `p(x.encode)` 組み込みメソッド `encode` は spinelean の Ruby にありません |
| `encode!` | 🔴 未 | 0 / 1 | `p(x.encode!)` 組み込みメソッド `encode!` は spinelean の Ruby にありません |
| `encoding` | 🔴 未 | 0 / 1 | `p(x.encoding)` 組み込みメソッド `encoding` は spinelean の Ruby にありません |
| `end_with?` | 🔴 未 | 0 / 3 | `p(x.end_with?)` 組み込みメソッド `end_with?` は spinelean の Ruby にありません |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?("l"))` 組み込みメソッド `eql?` は spinelean の Ruby にありません |
| `force_encoding` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `getbyte` | 🔴 未 | 0 / 1 | `p(x.getbyte(2))` 組み込みメソッド `getbyte` は spinelean の Ruby にありません |
| `grapheme_clusters` | 🔴 未 | 0 / 2 | `p(x.grapheme_clusters)` 組み込みメソッド `grapheme_clusters` は spinelean の Ruby にありません |
| `gsub` | 🔴 未 | 0 / 2 | `p(x.gsub("l", "lo"))` 組み込みメソッド `gsub` は spinelean の Ruby にありません |
| `gsub!` | 🔴 未 | 0 / 2 | `p(x.gsub!("l", "lo"))` 組み込みメソッド `gsub!` は spinelean の Ruby にありません |
| `hex` | 🔴 未 | 0 / 1 | `p(x.hex)` 組み込みメソッド `hex` は spinelean の Ruby にありません |
| `include?` | 🟢 済 | 1 / 1 |  |
| `index` | 🔴 未 | 0 / 1 | `p(x.index("l"))` 意味論の対象外 |
| `insert` | 🟢 済 | 1 / 1 |  |
| `inspect` | 🟢 済 | 1 / 1 |  |
| `intern` | 🔴 未 | 0 / 1 | `p(x.intern)` 組み込みメソッド `intern` は spinelean の Ruby にありません |
| `length` | 🟢 済 | 1 / 1 |  |
| `lines` | 🔴 未 | 0 / 3 | `p(x.lines)` 組み込みメソッド `lines` は spinelean の Ruby にありません |
| `ljust` | 🔴 未 | 0 / 2 | `p(x.ljust(2))` 組み込みメソッド `ljust` は spinelean の Ruby にありません |
| `lstrip` | 🔴 未 | 0 / 3 | `p(x.lstrip)` 組み込みメソッド `lstrip` は spinelean の Ruby にありません |
| `lstrip!` | 🔴 未 | 0 / 3 | `p(x.lstrip!)` 組み込みメソッド `lstrip!` は spinelean の Ruby にありません |
| `match` | 🔴 未 | 0 / 1 | `p(x.match("l"))` 組み込みメソッド `match` は spinelean の Ruby にありません |
| `match?` | 🔴 未 | 0 / 1 | `p(x.match?("l"))` 組み込みメソッド `match?` は spinelean の Ruby にありません |
| `next` | 🟢 済 | 1 / 1 |  |
| `next!` | 🔴 未 | 0 / 1 | `p(x.next!)` 組み込みメソッド `next!` は spinelean の Ruby にありません |
| `oct` | 🔴 未 | 0 / 1 | `p(x.oct)` 組み込みメソッド `oct` は spinelean の Ruby にありません |
| `ord` | 🟢 済 | 1 / 1 |  |
| `partition` | 🔴 未 | 0 / 1 | `p(x.partition("l"))` 意味論の対象外 |
| `prepend` | 🟢 済 | 3 / 3 |  |
| `replace` | 🟢 済 | 1 / 1 |  |
| `reverse` | 🟢 済 | 1 / 1 |  |
| `reverse!` | 🔴 未 | 0 / 1 | `p(x.reverse!)` 組み込みメソッド `reverse!` は spinelean の Ruby にありません |
| `rindex` | 🔴 未 | 0 / 1 | `p(x.rindex("l"))` 組み込みメソッド `rindex` は spinelean の Ruby にありません |
| `rjust` | 🔴 未 | 0 / 2 | `p(x.rjust(2))` 組み込みメソッド `rjust` は spinelean の Ruby にありません |
| `rpartition` | 🔴 未 | 0 / 1 | `p(x.rpartition("l"))` 組み込みメソッド `rpartition` は spinelean の Ruby にありません |
| `rstrip` | 🔴 未 | 0 / 3 | `p(x.rstrip)` 組み込みメソッド `rstrip` は spinelean の Ruby にありません |
| `rstrip!` | 🔴 未 | 0 / 3 | `p(x.rstrip!)` 組み込みメソッド `rstrip!` は spinelean の Ruby にありません |
| `scan` | 🔴 未 | 0 / 2 | `p(x.scan("l"))` 組み込みメソッド `scan` は spinelean の Ruby にありません |
| `scrub` | 🔴 未 | 0 / 2 | `p(x.scrub)` 組み込みメソッド `scrub` は spinelean の Ruby にありません |
| `scrub!` | 🔴 未 | 0 / 2 | `p(x.scrub!)` 組み込みメソッド `scrub!` は spinelean の Ruby にありません |
| `setbyte` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `size` | 🟢 済 | 1 / 1 |  |
| `slice` | 🔴 未 | 0 / 1 | `p(x.slice("l"))` 組み込みメソッド `slice` は spinelean の Ruby にありません |
| `slice!` | 🔴 未 | 0 / 1 | `p(x.slice!("l"))` 組み込みメソッド `slice!` は spinelean の Ruby にありません |
| `split` | 🟡 一部 | 2 / 3 | `p(x.split { \|v\| v })` ブロックつきの `split` は spinelean の Ruby にありません |
| `squeeze` | 🔴 未 | 0 / 3 | `p(x.squeeze)` 組み込みメソッド `squeeze` は spinelean の Ruby にありません |
| `squeeze!` | 🔴 未 | 0 / 3 | `p(x.squeeze!)` 組み込みメソッド `squeeze!` は spinelean の Ruby にありません |
| `start_with?` | 🔴 未 | 0 / 3 | `p(x.start_with?)` 組み込みメソッド `start_with?` は spinelean の Ruby にありません |
| `strip` | 🔴 未 | 0 / 3 | `p(x.strip)` 組み込みメソッド `strip` は spinelean の Ruby にありません |
| `strip!` | 🔴 未 | 0 / 3 | `p(x.strip!)` 組み込みメソッド `strip!` は spinelean の Ruby にありません |
| `sub` | 🔴 未 | 0 / 2 | `p(x.sub("l", "lo"))` 組み込みメソッド `sub` は spinelean の Ruby にありません |
| `sub!` | 🔴 未 | 0 / 2 | `p(x.sub!("l", "lo"))` 組み込みメソッド `sub!` は spinelean の Ruby にありません |
| `succ` | 🟢 済 | 1 / 1 |  |
| `succ!` | 🔴 未 | 0 / 1 | `p(x.succ!)` 組み込みメソッド `succ!` は spinelean の Ruby にありません |
| `sum` | 🔴 未 | 0 / 2 | `p(x.sum)` 意味論の対象外 |
| `swapcase` | 🔴 未 | 0 / 1 | `p(x.swapcase)` 組み込みメソッド `swapcase` は spinelean の Ruby にありません |
| `swapcase!` | 🔴 未 | 0 / 1 | `p(x.swapcase!)` 組み込みメソッド `swapcase!` は spinelean の Ruby にありません |
| `to_c` | 🔴 未 | 0 / 1 | `p(x.to_c)` 組み込みメソッド `to_c` は spinelean の Ruby にありません |
| `to_f` | 🔴 未 | 0 / 1 | `p(x.to_f)` 意味論の対象外 |
| `to_i` | 🟡 一部 | 1 / 2 | `p(x.to_i(2))` 意味論の対象外 |
| `to_r` | 🔴 未 | 0 / 1 | `p(x.to_r)` 組み込みメソッド `to_r` は spinelean の Ruby にありません |
| `to_s` | 🟢 済 | 1 / 1 |  |
| `to_str` | 🔴 未 | 0 / 1 | `p(x.to_str)` 組み込みメソッド `to_str` は spinelean の Ruby にありません |
| `to_sym` | 🟢 済 | 1 / 1 |  |
| `tr` | 🔴 未 | 0 / 1 | `p(x.tr("l", "lo"))` 組み込みメソッド `tr` は spinelean の Ruby にありません |
| `tr!` | ⚪ Spinel で動かず | 0 / 0 | `p(x.tr!("l", "lo"))` Spinel: 出力が CRuby と違う |
| `tr_s` | 🔴 未 | 0 / 1 | `p(x.tr_s("l", "lo"))` 組み込みメソッド `tr_s` は spinelean の Ruby にありません |
| `tr_s!` | 🔴 未 | 0 / 1 | `p(x.tr_s!("l", "lo"))` 組み込みメソッド `tr_s!` は spinelean の Ruby にありません |
| `undump` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `unicode_normalize` | ⚪ Spinel で動かず | 0 / 0 | `p(x.unicode_normalize)` Spinel: コンパイルできない: spinel: 1 refusal, nothing written |
| `unicode_normalize!` | ⚪ Spinel で動かず | 0 / 0 | `p(x.unicode_normalize!)` Spinel: コンパイルできない: spinel: 1 refusal, nothing written |
| `unicode_normalized?` | ⚪ Spinel で動かず | 0 / 0 | `p(x.unicode_normalized?)` Spinel: コンパイルできない: spinel: 1 refusal, nothing written |
| `unpack` | 🔴 未 | 0 / 2 | `p(x.unpack("l"))` 組み込みメソッド `unpack` は spinelean の Ruby にありません |
| `unpack1` | 🔴 未 | 0 / 1 | `p(x.unpack1("l"))` 組み込みメソッド `unpack1` は spinelean の Ruby にありません |
| `upcase` | 🟢 済 | 1 / 1 |  |
| `upcase!` | 🟢 済 | 1 / 1 |  |
| `upto` | 🔴 未 | 0 / 1 | `p(x.upto("l") { \|v\| v })` 意味論の対象外 |
| `valid_encoding?` | 🔴 未 | 0 / 1 | `p(x.valid_encoding?)` 組み込みメソッド `valid_encoding?` は spinelean の Ruby にありません |
| `<` | 🟢 済 | 1 / 1 |  |
| `<=` | 🟢 済 | 1 / 1 |  |
| `>` | 🟢 済 | 1 / 1 |  |
| `>=` | 🟢 済 | 1 / 1 |  |
| `between?` | 🔴 未 | 0 / 1 | `p(x.between?("l", "lo"))` 組み込みメソッド `between?` は spinelean の Ruby にありません |
| `clamp` | 🔴 未 | 0 / 1 | `p(x.clamp("l", "lo"))` 組み込みメソッド `clamp` は spinelean の Ruby にありません |
| `parse_csv` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_json` | ⚪ 数えられず | 0 / 0 | `p(x.to_json)` CRuby 単体では例外になった |

</details>

<details><summary><b>Symbol</b> 31.4% <code>███░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `<=>` | 🟢 済 | 1 / 1 |  |
| `==` | 🟢 済 | 1 / 1 |  |
| `===` | 🔴 未 | 0 / 1 | `p(x === :he)` 意味論の対象外 |
| `=~` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `[]` | 🔴 未 | 0 / 1 | `p(x[2])` 意味論の対象外 |
| `capitalize` | 🔴 未 | 0 / 1 | `p(x.capitalize)` 組み込みメソッド `capitalize` は spinelean の Ruby にありません |
| `casecmp` | 🔴 未 | 0 / 1 | `p(x.casecmp(:he))` 組み込みメソッド `casecmp` は spinelean の Ruby にありません |
| `casecmp?` | 🔴 未 | 0 / 1 | `p(x.casecmp?(:he))` 組み込みメソッド `casecmp?` は spinelean の Ruby にありません |
| `downcase` | 🔴 未 | 0 / 1 | `p(x.downcase)` 意味論の対象外 |
| `empty?` | 🔴 未 | 0 / 1 | `p(x.empty?)` 意味論の対象外 |
| `encoding` | 🔴 未 | 0 / 1 | `p(x.encoding)` 組み込みメソッド `encoding` は spinelean の Ruby にありません |
| `end_with?` | 🔴 未 | 0 / 2 | `p(x.end_with?)` 組み込みメソッド `end_with?` は spinelean の Ruby にありません |
| `id2name` | 🔴 未 | 0 / 1 | `p(x.id2name)` 組み込みメソッド `id2name` は spinelean の Ruby にありません |
| `inspect` | 🟢 済 | 1 / 1 |  |
| `intern` | 🔴 未 | 0 / 1 | `p(x.intern)` 組み込みメソッド `intern` は spinelean の Ruby にありません |
| `length` | 🟢 済 | 1 / 1 |  |
| `match` | 🔴 未 | 0 / 1 | `p(x.match("l"))` 組み込みメソッド `match` は spinelean の Ruby にありません |
| `match?` | 🔴 未 | 0 / 1 | `p(x.match?("l"))` 組み込みメソッド `match?` は spinelean の Ruby にありません |
| `name` | 🔴 未 | 0 / 1 | `p(x.name)` 組み込みメソッド `name` は spinelean の Ruby にありません |
| `next` | 🔴 未 | 0 / 1 | `p(x.next)` 意味論の対象外 |
| `size` | 🟢 済 | 1 / 1 |  |
| `slice` | 🔴 未 | 0 / 1 | `p(x.slice(2))` 組み込みメソッド `slice` は spinelean の Ruby にありません |
| `start_with?` | 🔴 未 | 0 / 2 | `p(x.start_with?)` 組み込みメソッド `start_with?` は spinelean の Ruby にありません |
| `succ` | 🔴 未 | 0 / 1 | `p(x.succ)` 意味論の対象外 |
| `swapcase` | 🔴 未 | 0 / 1 | `p(x.swapcase)` 組み込みメソッド `swapcase` は spinelean の Ruby にありません |
| `to_proc` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_s` | 🟢 済 | 1 / 1 |  |
| `to_sym` | 🟢 済 | 1 / 1 |  |
| `upcase` | 🔴 未 | 0 / 1 | `p(x.upcase)` 意味論の対象外 |
| `<` | 🟢 済 | 1 / 1 |  |
| `<=` | 🟢 済 | 1 / 1 |  |
| `>` | 🟢 済 | 1 / 1 |  |
| `>=` | 🟢 済 | 1 / 1 |  |
| `between?` | 🔴 未 | 0 / 1 | `p(x.between?(:he, :lo))` 組み込みメソッド `between?` は spinelean の Ruby にありません |
| `clamp` | 🔴 未 | 0 / 1 | `p(x.clamp(:he, :lo))` 組み込みメソッド `clamp` は spinelean の Ruby にありません |

</details>

<details><summary><b>Array</b> 45.9% <code>█████░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `&` | 🔴 未 | 0 / 1 | `p(x & [1, 4])` 組み込みメソッド `&` は spinelean の Ruby にありません |
| `*` | 🔴 未 | 0 / 1 | `p(x * 2)` 意味論の対象外 |
| `+` | 🔴 未 | 0 / 1 | `p(x + [1, 4])` 意味論の対象外 |
| `-` | 🟢 済 | 1 / 1 |  |
| `<<` | 🟢 済 | 1 / 1 |  |
| `<=>` | 🔴 未 | 0 / 1 | `p(x <=> [1, 4])` 意味論の対象外 |
| `==` | 🟢 済 | 1 / 1 |  |
| `[]` | 🟡 一部 | 1 / 2 | `p(x[2, 3])` 意味論の対象外 |
| `[]=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `all?` | 🟡 一部 | 2 / 3 | `p(x.all?([1, 4]))` 意味論の対象外 |
| `any?` | 🟡 一部 | 2 / 3 | `p(x.any?([1, 4]))` 意味論の対象外 |
| `append` | 🔴 未 | 0 / 3 | `p(x.append)` 組み込みメソッド `append` は spinelean の Ruby にありません |
| `assoc` | 🔴 未 | 0 / 1 | `p(x.assoc([1, 4]))` 組み込みメソッド `assoc` は spinelean の Ruby にありません |
| `at` | 🔴 未 | 0 / 1 | `p(x.at(2))` 組み込みメソッド `at` は spinelean の Ruby にありません |
| `bsearch` | 🔴 未 | 0 / 1 | `p(x.bsearch { \|v\| v })` ブロックつきの `bsearch` は spinelean の Ruby にありません |
| `bsearch_index` | 🔴 未 | 0 / 1 | `p(x.bsearch_index { \|v\| v })` ブロックつきの `bsearch_index` は spinelean の Ruby にありません |
| `clear` | 🔴 未 | 0 / 1 | `p(x.clear)` 意味論の対象外 |
| `collect` | 🟢 済 | 1 / 1 |  |
| `collect!` | 🔴 未 | 0 / 1 | `p(x.collect! { \|v\| v })` ブロックつきの `collect!` は spinelean の Ruby にありません |
| `combination` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `compact` | 🔴 未 | 0 / 1 | `p(x.compact)` 組み込みメソッド `compact` は spinelean の Ruby にありません |
| `compact!` | 🔴 未 | 0 / 1 | `p(x.compact!)` 組み込みメソッド `compact!` は spinelean の Ruby にありません |
| `concat` | 🔴 未 | 0 / 3 | `p(x.concat)` 意味論の対象外 |
| `count` | 🟢 済 | 3 / 3 |  |
| `cycle` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `deconstruct` | 🔴 未 | 0 / 1 | `p(x.deconstruct)` 組み込みメソッド `deconstruct` は spinelean の Ruby にありません |
| `delete` | 🟢 済 | 2 / 2 |  |
| `delete_at` | 🔴 未 | 0 / 1 | `p(x.delete_at(2))` 組み込みメソッド `delete_at` は spinelean の Ruby にありません |
| `delete_if` | 🔴 未 | 0 / 1 | `p(x.delete_if { \|v\| v })` ブロックつきの `delete_if` は spinelean の Ruby にありません |
| `detect` | 🟢 済 | 1 / 1 |  |
| `difference` | 🔴 未 | 0 / 3 | `p(x.difference)` 組み込みメソッド `difference` は spinelean の Ruby にありません |
| `dig` | 🔴 未 | 0 / 1 | `p(x.dig(2))` 組み込みメソッド `dig` は spinelean の Ruby にありません |
| `drop` | 🔴 未 | 0 / 1 | `p(x.drop(2))` 組み込みメソッド `drop` は spinelean の Ruby にありません |
| `drop_while` | 🟢 済 | 1 / 1 |  |
| `each` | 🟢 済 | 1 / 1 |  |
| `each_index` | 🔴 未 | 0 / 1 | `p(x.each_index { \|v\| v })` ブロックつきの `each_index` は spinelean の Ruby にありません |
| `empty?` | 🟢 済 | 1 / 1 |  |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?([1, 4]))` 組み込みメソッド `eql?` は spinelean の Ruby にありません |
| `fetch` | 🔴 未 | 0 / 2 | `p(x.fetch(2))` 意味論の対象外 |
| `fetch_values` | 🔴 未 | 0 / 2 | `p(x.fetch_values)` 組み込みメソッド `fetch_values` は spinelean の Ruby にありません |
| `fill` | 🔴 未 | 0 / 3 | `p(x.fill([1, 4]))` 組み込みメソッド `fill` は spinelean の Ruby にありません |
| `filter` | 🟢 済 | 1 / 1 |  |
| `filter!` | 🔴 未 | 0 / 1 | `p(x.filter! { \|v\| v })` ブロックつきの `filter!` は spinelean の Ruby にありません |
| `find` | 🟢 済 | 1 / 1 |  |
| `find_index` | 🟢 済 | 2 / 2 |  |
| `first` | 🟢 済 | 2 / 2 |  |
| `flatten` | 🔴 未 | 0 / 2 | `p(x.flatten)` 組み込みメソッド `flatten` は spinelean の Ruby にありません |
| `flatten!` | 🔴 未 | 0 / 2 | `p(x.flatten!)` 組み込みメソッド `flatten!` は spinelean の Ruby にありません |
| `include?` | 🟢 済 | 1 / 1 |  |
| `index` | 🟢 済 | 2 / 2 |  |
| `insert` | 🟢 済 | 2 / 2 |  |
| `inspect` | 🟢 済 | 1 / 1 |  |
| `intersect?` | 🔴 未 | 0 / 1 | `p(x.intersect?([1, 4]))` 組み込みメソッド `intersect?` は spinelean の Ruby にありません |
| `intersection` | 🔴 未 | 0 / 3 | `p(x.intersection)` 組み込みメソッド `intersection` は spinelean の Ruby にありません |
| `join` | 🟢 済 | 1 / 1 |  |
| `keep_if` | 🔴 未 | 0 / 1 | `p(x.keep_if { \|v\| v })` ブロックつきの `keep_if` は spinelean の Ruby にありません |
| `last` | 🟢 済 | 2 / 2 |  |
| `length` | 🟢 済 | 1 / 1 |  |
| `map` | 🟢 済 | 1 / 1 |  |
| `map!` | 🔴 未 | 0 / 1 | `p(x.map! { \|v\| v })` ブロックつきの `map!` は spinelean の Ruby にありません |
| `max` | 🟡 一部 | 1 / 3 | `p(x.max(2))` 意味論の対象外 |
| `min` | 🟡 一部 | 1 / 3 | `p(x.min(2))` 意味論の対象外 |
| `minmax` | 🟢 済 | 1 / 1 |  |
| `none?` | 🟡 一部 | 2 / 3 | `p(x.none?([1, 4]))` 意味論の対象外 |
| `one?` | 🔴 未 | 0 / 3 | `p(x.one?)` 組み込みメソッド `one?` は spinelean の Ruby にありません |
| `pack` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `permutation` | 🔴 未 | 0 / 1 | `p(x.permutation { \|v\| v })` ブロックつきの `permutation` は spinelean の Ruby にありません |
| `pop` | 🟡 一部 | 1 / 2 | `p(x.pop(2))` 意味論の対象外 |
| `prepend` | 🟢 済 | 3 / 3 |  |
| `product` | 🔴 未 | 0 / 3 | `p(x.product)` 組み込みメソッド `product` は spinelean の Ruby にありません |
| `push` | 🟡 一部 | 1 / 3 | `p(x.push)` 意味論の対象外 |
| `rassoc` | 🔴 未 | 0 / 1 | `p(x.rassoc([1, 4]))` 組み込みメソッド `rassoc` は spinelean の Ruby にありません |
| `reject` | 🟢 済 | 1 / 1 |  |
| `reject!` | 🔴 未 | 0 / 1 | `p(x.reject! { \|v\| v })` ブロックつきの `reject!` は spinelean の Ruby にありません |
| `repeated_combination` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `repeated_permutation` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `replace` | 🔴 未 | 0 / 1 | `p(x.replace([1, 4]))` 意味論の対象外 |
| `reverse` | 🟢 済 | 1 / 1 |  |
| `reverse!` | 🔴 未 | 0 / 1 | `p(x.reverse!)` 組み込みメソッド `reverse!` は spinelean の Ruby にありません |
| `reverse_each` | 🟢 済 | 1 / 1 |  |
| `rfind` | 🔴 未 | 0 / 1 | `p(x.rfind { \|v\| v })` ブロックつきの `rfind` は spinelean の Ruby にありません |
| `rindex` | 🔴 未 | 0 / 2 | `p(x.rindex([1, 4]))` 組み込みメソッド `rindex` は spinelean の Ruby にありません |
| `rotate` | 🟢 済 | 2 / 2 |  |
| `rotate!` | 🟢 済 | 2 / 2 |  |
| `select` | 🟢 済 | 1 / 1 |  |
| `select!` | 🔴 未 | 0 / 1 | `p(x.select! { \|v\| v })` ブロックつきの `select!` は spinelean の Ruby にありません |
| `shift` | 🟢 済 | 2 / 2 |  |
| `size` | 🟢 済 | 1 / 1 |  |
| `slice` | 🔴 未 | 0 / 2 | `p(x.slice(2))` 組み込みメソッド `slice` は spinelean の Ruby にありません |
| `slice!` | 🔴 未 | 0 / 2 | `p(x.slice!(2))` 組み込みメソッド `slice!` は spinelean の Ruby にありません |
| `sort` | 🟡 一部 | 1 / 2 | `p(x.sort { \|v\| v })` 意味論の対象外 |
| `sort!` | 🔴 未 | 0 / 2 | `p(x.sort!)` 組み込みメソッド `sort!` は spinelean の Ruby にありません |
| `sort_by!` | 🔴 未 | 0 / 1 | `p(x.sort_by! { \|v\| v })` ブロックつきの `sort_by!` は spinelean の Ruby にありません |
| `sum` | 🟢 済 | 3 / 3 |  |
| `take` | 🟢 済 | 1 / 1 |  |
| `take_while` | 🟢 済 | 1 / 1 |  |
| `to_a` | 🔴 未 | 0 / 1 | `p(x.to_a)` 意味論の対象外 |
| `to_ary` | 🔴 未 | 0 / 1 | `p(x.to_ary)` 組み込みメソッド `to_ary` は spinelean の Ruby にありません |
| `to_h` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_s` | 🟢 済 | 1 / 1 |  |
| `transpose` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `union` | 🔴 未 | 0 / 3 | `p(x.union)` 組み込みメソッド `union` は spinelean の Ruby にありません |
| `uniq` | 🟢 済 | 2 / 2 |  |
| `uniq!` | 🔴 未 | 0 / 2 | `p(x.uniq!)` 組み込みメソッド `uniq!` は spinelean の Ruby にありません |
| `unshift` | 🟢 済 | 3 / 3 |  |
| `values_at` | 🔴 未 | 0 / 3 | `p(x.values_at)` 組み込みメソッド `values_at` は spinelean の Ruby にありません |
| `zip` | 🟢 済 | 3 / 3 |  |
| `\|` | 🔴 未 | 0 / 1 | `p(x \| [1, 4])` 組み込みメソッド `\|` は spinelean の Ruby にありません |
| `chunk` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `chunk_while` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `collect_concat` | 🟢 済 | 1 / 1 |  |
| `each_cons` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_entry` | 🔴 未 | 0 / 1 | `p(x.each_entry { \|v\| v })` ブロックつきの `each_entry` は spinelean の Ruby にありません |
| `each_slice` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_with_index` | 🔴 未 | 0 / 1 | `p(x.each_with_index { \|v\| v })` 意味論の対象外 |
| `each_with_object` | 🔴 未 | 0 / 1 | `p(x.each_with_object([1, 4]) { \|v\| v })` 意味論の対象外 |
| `entries` | 🟢 済 | 1 / 1 |  |
| `filter_map` | 🟢 済 | 1 / 1 |  |
| `find_all` | 🟢 済 | 1 / 1 |  |
| `flat_map` | 🟢 済 | 1 / 1 |  |
| `grep` | 🔴 未 | 0 / 1 | `p(x.grep([1, 4]))` 組み込みメソッド `grep` は spinelean の Ruby にありません |
| `grep_v` | 🔴 未 | 0 / 2 | `p(x.grep_v([1, 4]))` 組み込みメソッド `grep_v` は spinelean の Ruby にありません |
| `group_by` | 🟢 済 | 1 / 1 |  |
| `inject` | 🔴 未 | 0 / 1 | `p(x.inject { \|v\| v })` 意味論の対象外 |
| `lazy` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `max_by` | 🟢 済 | 1 / 1 |  |
| `member?` | 🟢 済 | 1 / 1 |  |
| `min_by` | 🟢 済 | 1 / 1 |  |
| `minmax_by` | 🟢 済 | 1 / 1 |  |
| `partition` | 🟢 済 | 1 / 1 |  |
| `reduce` | 🔴 未 | 0 / 1 | `p(x.reduce { \|v\| v })` 意味論の対象外 |
| `slice_after` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_before` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_when` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `sort_by` | 🟢 済 | 1 / 1 |  |
| `tally` | 🟢 済 | 1 / 1 |  |
| `to_csv` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_json` | ⚪ 数えられず | 0 / 0 | `p(x.to_json)` CRuby 単体では例外になった |

</details>

<details><summary><b>Hash</b> 27.5% <code>███░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `<` | 🔴 未 | 0 / 1 | `p(x < { c: 3 })` 意味論の対象外 |
| `<=` | 🔴 未 | 0 / 1 | `p(x <= { c: 3 })` 意味論の対象外 |
| `==` | 🟢 済 | 1 / 1 |  |
| `>` | 🔴 未 | 0 / 1 | `p(x > { c: 3 })` 意味論の対象外 |
| `>=` | 🔴 未 | 0 / 1 | `p(x >= { c: 3 })` 意味論の対象外 |
| `[]` | 🔴 未 | 0 / 1 | `p(x[{ c: 3 }])` 意味論の対象外 |
| `[]=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `any?` | 🟡 一部 | 2 / 3 | `p(x.any?({ c: 3 }))` 意味論の対象外 |
| `assoc` | 🔴 未 | 0 / 1 | `p(x.assoc({ c: 3 }))` 組み込みメソッド `assoc` は spinelean の Ruby にありません |
| `clear` | 🔴 未 | 0 / 1 | `p(x.clear)` 意味論の対象外 |
| `compact` | 🔴 未 | 0 / 1 | `p(x.compact)` 組み込みメソッド `compact` は spinelean の Ruby にありません |
| `compact!` | 🔴 未 | 0 / 1 | `p(x.compact!)` 組み込みメソッド `compact!` は spinelean の Ruby にありません |
| `compare_by_identity` | ⚪ Spinel で動かず | 0 / 0 | `p(x.compare_by_identity)` Spinel: コンパイルできない: spinel: 1 refusal, nothing written |
| `compare_by_identity?` | 🔴 未 | 0 / 1 | `p(x.compare_by_identity?)` 組み込みメソッド `compare_by_identity?` は spinelean の Ruby にありません |
| `deconstruct_keys` | 🔴 未 | 0 / 1 | `p(x.deconstruct_keys({ c: 3 }))` 組み込みメソッド `deconstruct_keys` は spinelean の Ruby にありません |
| `default` | 🔴 未 | 0 / 2 | `p(x.default)` 組み込みメソッド `default` は spinelean の Ruby にありません |
| `default=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `default_proc` | 🔴 未 | 0 / 1 | `p(x.default_proc)` 組み込みメソッド `default_proc` は spinelean の Ruby にありません |
| `default_proc=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `delete` | 🔴 未 | 0 / 1 | `p(x.delete({ c: 3 }))` 意味論の対象外 |
| `delete_if` | 🔴 未 | 0 / 1 | `p(x.delete_if { \|v\| v })` ブロックつきの `delete_if` は spinelean の Ruby にありません |
| `dig` | 🔴 未 | 0 / 1 | `p(x.dig({ c: 3 }))` 組み込みメソッド `dig` は spinelean の Ruby にありません |
| `each` | 🔴 未 | 0 / 1 | `p(x.each { \|v\| v })` 意味論の対象外 |
| `each_key` | 🔴 未 | 0 / 1 | `p(x.each_key { \|v\| v })` ブロックつきの `each_key` は spinelean の Ruby にありません |
| `each_pair` | 🔴 未 | 0 / 1 | `p(x.each_pair { \|v\| v })` 意味論の対象外 |
| `each_value` | 🔴 未 | 0 / 1 | `p(x.each_value { \|v\| v })` ブロックつきの `each_value` は spinelean の Ruby にありません |
| `empty?` | 🟢 済 | 1 / 1 |  |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?({ c: 3 }))` 組み込みメソッド `eql?` は spinelean の Ruby にありません |
| `except` | 🔴 未 | 0 / 3 | `p(x.except)` 組み込みメソッド `except` は spinelean の Ruby にありません |
| `fetch` | 🟡 一部 | 1 / 2 | `p(x.fetch({ c: 3 }, { a: 5 }))` 意味論の対象外 |
| `fetch_values` | 🔴 未 | 0 / 2 | `p(x.fetch_values)` 組み込みメソッド `fetch_values` は spinelean の Ruby にありません |
| `filter` | 🔴 未 | 0 / 1 | `p(x.filter { \|v\| v })` 意味論の対象外 |
| `filter!` | 🔴 未 | 0 / 1 | `p(x.filter! { \|v\| v })` ブロックつきの `filter!` は spinelean の Ruby にありません |
| `flatten` | 🔴 未 | 0 / 2 | `p(x.flatten)` 組み込みメソッド `flatten` は spinelean の Ruby にありません |
| `has_key?` | 🔴 未 | 0 / 1 | `p(x.has_key?({ c: 3 }))` 意味論の対象外 |
| `has_value?` | 🔴 未 | 0 / 1 | `p(x.has_value?({ c: 3 }))` 組み込みメソッド `has_value?` は spinelean の Ruby にありません |
| `include?` | 🔴 未 | 0 / 1 | `p(x.include?({ c: 3 }))` 意味論の対象外 |
| `inspect` | 🟢 済 | 1 / 1 |  |
| `invert` | 🔴 未 | 0 / 1 | `p(x.invert)` 組み込みメソッド `invert` は spinelean の Ruby にありません |
| `keep_if` | 🔴 未 | 0 / 1 | `p(x.keep_if { \|v\| v })` ブロックつきの `keep_if` は spinelean の Ruby にありません |
| `key` | 🔴 未 | 0 / 1 | `p(x.key({ c: 3 }))` 組み込みメソッド `key` は spinelean の Ruby にありません |
| `key?` | 🔴 未 | 0 / 1 | `p(x.key?({ c: 3 }))` 意味論の対象外 |
| `keys` | 🟢 済 | 1 / 1 |  |
| `length` | 🟢 済 | 1 / 1 |  |
| `member?` | 🔴 未 | 0 / 1 | `p(x.member?({ c: 3 }))` 意味論の対象外 |
| `merge` | 🔴 未 | 0 / 3 | `p(x.merge)` 組み込みメソッド `merge` は spinelean の Ruby にありません |
| `merge!` | 🔴 未 | 0 / 3 | `p(x.merge!)` 組み込みメソッド `merge!` は spinelean の Ruby にありません |
| `rassoc` | 🔴 未 | 0 / 1 | `p(x.rassoc({ c: 3 }))` 組み込みメソッド `rassoc` は spinelean の Ruby にありません |
| `rehash` | 🔴 未 | 0 / 1 | `p(x.rehash)` 組み込みメソッド `rehash` は spinelean の Ruby にありません |
| `reject` | 🔴 未 | 0 / 1 | `p(x.reject { \|v\| v })` 意味論の対象外 |
| `reject!` | 🔴 未 | 0 / 1 | `p(x.reject! { \|v\| v })` ブロックつきの `reject!` は spinelean の Ruby にありません |
| `replace` | 🔴 未 | 0 / 1 | `p(x.replace({ c: 3 }))` 意味論の対象外 |
| `select` | 🔴 未 | 0 / 1 | `p(x.select { \|v\| v })` 意味論の対象外 |
| `select!` | 🔴 未 | 0 / 1 | `p(x.select! { \|v\| v })` ブロックつきの `select!` は spinelean の Ruby にありません |
| `shift` | 🔴 未 | 0 / 1 | `p(x.shift)` 意味論の対象外 |
| `size` | 🟢 済 | 1 / 1 |  |
| `slice` | 🔴 未 | 0 / 3 | `p(x.slice)` 組み込みメソッド `slice` は spinelean の Ruby にありません |
| `store` | 🔴 未 | 0 / 1 | `p(x.store({ c: 3 }, { a: 5 }))` 組み込みメソッド `store` は spinelean の Ruby にありません |
| `to_a` | 🟢 済 | 1 / 1 |  |
| `to_h` | 🔴 未 | 0 / 1 | `p(x.to_h)` 意味論の対象外 |
| `to_hash` | 🔴 未 | 0 / 1 | `p(x.to_hash)` 組み込みメソッド `to_hash` は spinelean の Ruby にありません |
| `to_proc` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_s` | 🟢 済 | 1 / 1 |  |
| `transform_keys` | 🔴 未 | 0 / 2 | `p(x.transform_keys({ c: 3 }))` 組み込みメソッド `transform_keys` は spinelean の Ruby にありません |
| `transform_keys!` | 🔴 未 | 0 / 2 | `p(x.transform_keys!({ c: 3 }))` 組み込みメソッド `transform_keys!` は spinelean の Ruby にありません |
| `transform_values` | 🔴 未 | 0 / 1 | `p(x.transform_values { \|v\| v })` ブロックつきの `transform_values` は spinelean の Ruby にありません |
| `transform_values!` | 🔴 未 | 0 / 1 | `p(x.transform_values! { \|v\| v })` ブロックつきの `transform_values!` は spinelean の Ruby にありません |
| `update` | 🔴 未 | 0 / 3 | `p(x.update)` 組み込みメソッド `update` は spinelean の Ruby にありません |
| `value?` | 🔴 未 | 0 / 1 | `p(x.value?({ c: 3 }))` 組み込みメソッド `value?` は spinelean の Ruby にありません |
| `values` | 🟢 済 | 1 / 1 |  |
| `values_at` | 🔴 未 | 0 / 3 | `p(x.values_at)` 組み込みメソッド `values_at` は spinelean の Ruby にありません |
| `all?` | 🟡 一部 | 2 / 3 | `p(x.all?({ c: 3 }))` 意味論の対象外 |
| `chunk` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `chunk_while` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `collect` | 🟢 済 | 1 / 1 |  |
| `collect_concat` | 🟢 済 | 1 / 1 |  |
| `count` | 🟡 一部 | 1 / 3 | `p(x.count({ c: 3 }))` 意味論の対象外 |
| `cycle` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `detect` | 🟢 済 | 1 / 1 |  |
| `drop` | 🔴 未 | 0 / 1 | `p(x.drop(1))` 組み込みメソッド `drop` は spinelean の Ruby にありません |
| `drop_while` | 🟢 済 | 1 / 1 |  |
| `each_cons` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_entry` | 🔴 未 | 0 / 1 | `p(x.each_entry { \|v\| v })` ブロックつきの `each_entry` は spinelean の Ruby にありません |
| `each_slice` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_with_index` | 🟢 済 | 1 / 1 |  |
| `each_with_object` | 🟢 済 | 1 / 1 |  |
| `entries` | 🟢 済 | 1 / 1 |  |
| `filter_map` | 🟢 済 | 1 / 1 |  |
| `find` | 🟢 済 | 1 / 1 |  |
| `find_all` | 🟢 済 | 1 / 1 |  |
| `find_index` | 🟢 済 | 1 / 1 |  |
| `first` | 🟢 済 | 2 / 2 |  |
| `flat_map` | 🟢 済 | 1 / 1 |  |
| `grep` | 🔴 未 | 0 / 1 | `p(x.grep({ c: 3 }))` 組み込みメソッド `grep` は spinelean の Ruby にありません |
| `grep_v` | 🔴 未 | 0 / 2 | `p(x.grep_v({ c: 3 }))` 組み込みメソッド `grep_v` は spinelean の Ruby にありません |
| `group_by` | 🔴 未 | 0 / 1 | `p(x.group_by { \|v\| v })` 意味論の対象外 |
| `inject` | 🟢 済 | 1 / 1 |  |
| `lazy` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `map` | 🔴 未 | 0 / 1 | `p(x.map { \|v\| v })` 意味論の対象外 |
| `max` | 🔴 未 | 0 / 2 | `p(x.max)` 意味論の対象外 |
| `max_by` | 🔴 未 | 0 / 1 | `p(x.max_by { \|v\| v })` 意味論の対象外 |
| `min` | 🔴 未 | 0 / 2 | `p(x.min)` 意味論の対象外 |
| `min_by` | 🔴 未 | 0 / 1 | `p(x.min_by { \|v\| v })` 意味論の対象外 |
| `minmax` | 🔴 未 | 0 / 1 | `p(x.minmax)` 意味論の対象外 |
| `minmax_by` | 🔴 未 | 0 / 1 | `p(x.minmax_by { \|v\| v })` 意味論の対象外 |
| `none?` | 🟡 一部 | 2 / 3 | `p(x.none?({ c: 3 }))` 意味論の対象外 |
| `one?` | 🔴 未 | 0 / 3 | `p(x.one?)` 組み込みメソッド `one?` は spinelean の Ruby にありません |
| `partition` | 🟢 済 | 1 / 1 |  |
| `reduce` | 🟢 済 | 1 / 1 |  |
| `reverse_each` | 🟢 済 | 1 / 1 |  |
| `slice_after` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_before` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_when` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `sort` | 🔴 未 | 0 / 1 | `p(x.sort)` 意味論の対象外 |
| `sort_by` | 🔴 未 | 0 / 1 | `p(x.sort_by { \|v\| v })` 意味論の対象外 |
| `sum` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `take` | 🟢 済 | 1 / 1 |  |
| `take_while` | 🟢 済 | 1 / 1 |  |
| `tally` | 🔴 未 | 0 / 1 | `p(x.tally)` 意味論の対象外 |
| `to_json` | ⚪ 数えられず | 0 / 0 | `p(x.to_json)` CRuby 単体では例外になった |
| `uniq` | 🟡 一部 | 1 / 2 | `p(x.uniq { \|v\| v })` 意味論の対象外 |

</details>

<details><summary><b>Range</b> 69.4% <code>███████░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `%` | ⚪ Spinel で動かず | 0 / 0 | `p(x % 2)` Spinel: 出力が CRuby と違う |
| `==` | 🟢 済 | 1 / 1 |  |
| `===` | 🟢 済 | 1 / 1 |  |
| `begin` | 🟢 済 | 1 / 1 |  |
| `bsearch` | 🔴 未 | 0 / 1 | `p(x.bsearch { \|v\| v })` ブロックつきの `bsearch` は spinelean の Ruby にありません |
| `count` | 🟡 一部 | 2 / 3 | `p(x.count((2..3)))` 意味論の対象外 |
| `cover?` | 🟢 済 | 1 / 1 |  |
| `each` | 🟢 済 | 1 / 1 |  |
| `end` | 🟢 済 | 1 / 1 |  |
| `entries` | 🟢 済 | 1 / 1 |  |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?((2..3)))` 組み込みメソッド `eql?` は spinelean の Ruby にありません |
| `exclude_end?` | 🟢 済 | 1 / 1 |  |
| `first` | 🟢 済 | 2 / 2 |  |
| `include?` | 🟢 済 | 1 / 1 |  |
| `inspect` | 🟢 済 | 1 / 1 |  |
| `last` | 🟢 済 | 2 / 2 |  |
| `max` | 🟡 一部 | 1 / 2 | `p(x.max(2))` 意味論の対象外 |
| `member?` | 🟢 済 | 1 / 1 |  |
| `min` | 🟡 一部 | 1 / 2 | `p(x.min(2))` 意味論の対象外 |
| `minmax` | 🟢 済 | 1 / 1 |  |
| `overlap?` | 🔴 未 | 0 / 1 | `p(x.overlap?((2..3)))` 組み込みメソッド `overlap?` は spinelean の Ruby にありません |
| `reverse_each` | 🟢 済 | 1 / 1 |  |
| `size` | 🟢 済 | 1 / 1 |  |
| `step` | 🔴 未 | 0 / 1 | `p(x.step { \|v\| v })` 意味論の対象外 |
| `to_a` | 🟢 済 | 1 / 1 |  |
| `to_s` | 🟢 済 | 1 / 1 |  |
| `to_set` | 🔴 未 | 0 / 2 | `p(x.to_set)` 組み込みメソッド `to_set` は spinelean の Ruby にありません |
| `all?` | 🟡 一部 | 2 / 3 | `p(x.all?((2..3)))` 意味論の対象外 |
| `any?` | 🟡 一部 | 2 / 3 | `p(x.any?((2..3)))` 意味論の対象外 |
| `chunk` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `chunk_while` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `collect` | 🟢 済 | 1 / 1 |  |
| `collect_concat` | 🟢 済 | 1 / 1 |  |
| `compact` | ⚪ Spinel で動かず | 0 / 0 | `p(x.compact)` Spinel: NoMethodError |
| `cycle` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `detect` | 🟢 済 | 1 / 1 |  |
| `drop` | 🔴 未 | 0 / 1 | `p(x.drop(2))` 組み込みメソッド `drop` は spinelean の Ruby にありません |
| `drop_while` | 🟢 済 | 1 / 1 |  |
| `each_cons` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_entry` | 🔴 未 | 0 / 1 | `p(x.each_entry { \|v\| v })` ブロックつきの `each_entry` は spinelean の Ruby にありません |
| `each_slice` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_with_index` | 🔴 未 | 0 / 1 | `p(x.each_with_index { \|v\| v })` 意味論の対象外 |
| `each_with_object` | 🔴 未 | 0 / 1 | `p(x.each_with_object((2..3)) { \|v\| v })` 意味論の対象外 |
| `filter` | 🟢 済 | 1 / 1 |  |
| `filter_map` | 🟢 済 | 1 / 1 |  |
| `find` | 🟢 済 | 1 / 1 |  |
| `find_all` | 🟢 済 | 1 / 1 |  |
| `find_index` | 🟢 済 | 2 / 2 |  |
| `flat_map` | 🟢 済 | 1 / 1 |  |
| `grep` | 🔴 未 | 0 / 2 | `p(x.grep((2..3)))` 組み込みメソッド `grep` は spinelean の Ruby にありません |
| `grep_v` | 🔴 未 | 0 / 2 | `p(x.grep_v((2..3)))` 組み込みメソッド `grep_v` は spinelean の Ruby にありません |
| `group_by` | 🟢 済 | 1 / 1 |  |
| `inject` | 🔴 未 | 0 / 1 | `p(x.inject { \|v\| v })` 意味論の対象外 |
| `lazy` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `map` | 🟢 済 | 1 / 1 |  |
| `max_by` | 🟢 済 | 1 / 1 |  |
| `min_by` | 🟢 済 | 1 / 1 |  |
| `minmax_by` | 🟢 済 | 1 / 1 |  |
| `none?` | 🟡 一部 | 2 / 3 | `p(x.none?((2..3)))` 意味論の対象外 |
| `one?` | 🔴 未 | 0 / 3 | `p(x.one?)` 組み込みメソッド `one?` は spinelean の Ruby にありません |
| `partition` | 🟢 済 | 1 / 1 |  |
| `reduce` | 🔴 未 | 0 / 1 | `p(x.reduce { \|v\| v })` 意味論の対象外 |
| `reject` | 🟢 済 | 1 / 1 |  |
| `select` | 🟢 済 | 1 / 1 |  |
| `slice_after` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_before` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_when` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `sort` | 🟡 一部 | 1 / 2 | `p(x.sort { \|v\| v })` 意味論の対象外 |
| `sort_by` | 🟢 済 | 1 / 1 |  |
| `sum` | 🟢 済 | 3 / 3 |  |
| `take` | 🟢 済 | 1 / 1 |  |
| `take_while` | 🟢 済 | 1 / 1 |  |
| `tally` | 🟢 済 | 1 / 1 |  |
| `to_h` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `uniq` | 🟢 済 | 2 / 2 |  |

</details>

<details><summary><b>NilClass</b> 12.5% <code>█░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `&` | 🔴 未 | 0 / 1 | `p(x & nil)` 組み込みメソッド `&` は spinelean の Ruby にありません |
| `===` | 🔴 未 | 0 / 1 | `p(x === nil)` 意味論の対象外 |
| `=~` | 🔴 未 | 0 / 1 | `p(x =~ nil)` 組み込みメソッド `=~` は spinelean の Ruby にありません |
| `^` | 🔴 未 | 0 / 1 | `p(x ^ nil)` 組み込みメソッド `^` は spinelean の Ruby にありません |
| `inspect` | 🟢 済 | 1 / 1 |  |
| `nil?` | 🔴 未 | 0 / 1 | `p(x.nil?)` 組み込みメソッド `nil?` は spinelean の Ruby にありません |
| `rationalize` | 🔴 未 | 0 / 2 | `p(x.rationalize)` 組み込みメソッド `rationalize` は spinelean の Ruby にありません |
| `to_a` | 🔴 未 | 0 / 1 | `p(x.to_a)` 意味論の対象外 |
| `to_c` | 🔴 未 | 0 / 1 | `p(x.to_c)` 組み込みメソッド `to_c` は spinelean の Ruby にありません |
| `to_f` | 🔴 未 | 0 / 1 | `p(x.to_f)` 意味論の対象外 |
| `to_h` | 🔴 未 | 0 / 1 | `p(x.to_h)` 意味論の対象外 |
| `to_i` | 🔴 未 | 0 / 1 | `p(x.to_i)` 意味論の対象外 |
| `to_json` | ⚪ 数えられず | 0 / 0 | `p(x.to_json)` CRuby 単体では例外になった |
| `to_r` | 🔴 未 | 0 / 1 | `p(x.to_r)` 組み込みメソッド `to_r` は spinelean の Ruby にありません |
| `to_s` | 🟢 済 | 1 / 1 |  |
| `\|` | 🔴 未 | 0 / 1 | `p(x \| nil)` 組み込みメソッド `\|` は spinelean の Ruby にありません |

</details>

<details><summary><b>TrueClass</b> 33.3% <code>███░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `&` | 🔴 未 | 0 / 1 | `p(x & true)` 組み込みメソッド `&` は spinelean の Ruby にありません |
| `===` | 🔴 未 | 0 / 1 | `p(x === true)` 意味論の対象外 |
| `^` | 🔴 未 | 0 / 1 | `p(x ^ true)` 組み込みメソッド `^` は spinelean の Ruby にありません |
| `inspect` | 🟢 済 | 1 / 1 |  |
| `to_json` | ⚪ 数えられず | 0 / 0 | `p(x.to_json)` CRuby 単体では例外になった |
| `to_s` | 🟢 済 | 1 / 1 |  |
| `\|` | 🔴 未 | 0 / 1 | `p(x \| true)` 組み込みメソッド `\|` は spinelean の Ruby にありません |

</details>

<details><summary><b>Proc</b> 25.0% <code>███░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `<<` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `==` | 🟢 済 | 1 / 1 |  |
| `>>` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `arity` | 🔴 未 | 0 / 1 | `p(x.arity)` 組み込みメソッド `arity` は spinelean の Ruby にありません |
| `curry` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?(proc { \|v\| v }))` 組み込みメソッド `eql?` は spinelean の Ruby にありません |
| `inspect` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `lambda?` | 🔴 未 | 0 / 1 | `p(x.lambda?)` 組み込みメソッド `lambda?` は spinelean の Ruby にありません |
| `parameters` | 🔴 未 | 0 / 1 | `p(x.parameters)` 組み込みメソッド `parameters` は spinelean の Ruby にありません |
| `ruby2_keywords` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `source_location` | 🔴 未 | 0 / 1 | `p(x.source_location)` 組み込みメソッド `source_location` は spinelean の Ruby にありません |
| `to_proc` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_s` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `call` | 🟢 済 | 3 / 3 |  |
| `[]` | 🔴 未 | 0 / 3 | `p(x[])` 意味論の対象外 |
| `===` | 🔴 未 | 0 / 1 | `p(x === 1)` 意味論の対象外 |
| `yield` | 🔴 未 | 0 / 3 | `p(x.yield)` 組み込みメソッド `yield` は spinelean の Ruby にありません |

</details>

<details><summary><b>Kernel</b> 43.8% <code>████░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `String` | 🔴 未 | 0 / 1 | `p(String(1))` Kernel のメソッド `String` は spinelean の Ruby にありません |
| `Integer` | 🔴 未 | 0 / 1 | `p(Integer(1))` Kernel のメソッド `Integer` は spinelean の Ruby にありません |
| `Float` | 🔴 未 | 0 / 1 | `p(Float(1))` Kernel のメソッド `Float` は spinelean の Ruby にありません |
| `Array` | 🔴 未 | 0 / 1 | `p(Array(1))` Kernel のメソッド `Array` は spinelean の Ruby にありません |
| `Rational` | 🔴 未 | 0 / 2 | `p(Rational(1))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `Complex` | 🔴 未 | 0 / 2 | `p(Complex(1))` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `puts` | 🟢 済 | 2 / 2 |  |
| `print` | 🟡 一部 | 2 / 3 | `p(print())` 引数のない `print` は spinelean の Ruby にありません（`print` は `$_` を出し、`format` は ArgumentError） |
| `p` | 🟢 済 | 3 / 3 |  |

</details>

<details><summary><b>Enumerator</b> 75.7% <code>████████░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `+` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `all?` | 🟢 済 | 1 / 1 |  |
| `any?` | 🟢 済 | 1 / 1 |  |
| `chunk` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `chunk_while` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `collect` | 🟢 済 | 1 / 1 |  |
| `collect_concat` | 🟢 済 | 1 / 1 |  |
| `compact` | 🔴 未 | 0 / 1 | `p(x.compact)` 組み込みメソッド `compact` は spinelean の Ruby にありません |
| `count` | 🟢 済 | 3 / 3 |  |
| `cycle` | 🔴 未 | 0 / 1 | `p(x.cycle(1) { \|v\| v })` ブロックつきの `cycle` は spinelean の Ruby にありません |
| `detect` | 🟢 済 | 1 / 1 |  |
| `drop` | 🔴 未 | 0 / 1 | `p(x.drop(1))` 組み込みメソッド `drop` は spinelean の Ruby にありません |
| `drop_while` | 🟢 済 | 1 / 1 |  |
| `each_cons` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_slice` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_with_index` | 🟢 済 | 1 / 1 |  |
| `each_with_object` | 🟢 済 | 1 / 1 |  |
| `feed` | 🔴 未 | 0 / 1 | `p(x.feed(1))` 組み込みメソッド `feed` は spinelean の Ruby にありません |
| `filter` | 🟢 済 | 1 / 1 |  |
| `filter_map` | 🟢 済 | 1 / 1 |  |
| `find` | 🟢 済 | 1 / 1 |  |
| `find_all` | 🟢 済 | 1 / 1 |  |
| `find_index` | 🟢 済 | 2 / 2 |  |
| `first` | 🟢 済 | 2 / 2 |  |
| `flat_map` | 🟢 済 | 1 / 1 |  |
| `grep` | 🔴 未 | 0 / 2 | `p(x.grep(1))` 組み込みメソッド `grep` は spinelean の Ruby にありません |
| `grep_v` | 🔴 未 | 0 / 2 | `p(x.grep_v(1))` 組み込みメソッド `grep_v` は spinelean の Ruby にありません |
| `group_by` | 🟢 済 | 1 / 1 |  |
| `include?` | 🟢 済 | 1 / 1 |  |
| `inject` | 🟢 済 | 1 / 1 |  |
| `inspect` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `lazy` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `map` | 🟢 済 | 1 / 1 |  |
| `max` | 🟡 一部 | 1 / 3 | `p(x.max(1))` 意味論の対象外 |
| `max_by` | 🟢 済 | 1 / 1 |  |
| `member?` | 🟢 済 | 1 / 1 |  |
| `min` | 🟡 一部 | 1 / 3 | `p(x.min(1))` 意味論の対象外 |
| `min_by` | 🟢 済 | 1 / 1 |  |
| `minmax` | 🟢 済 | 1 / 1 |  |
| `minmax_by` | 🟢 済 | 1 / 1 |  |
| `next` | 🟢 済 | 1 / 1 |  |
| `next_values` | 🔴 未 | 0 / 1 | `p(x.next_values)` 組み込みメソッド `next_values` は spinelean の Ruby にありません |
| `none?` | 🟢 済 | 1 / 1 |  |
| `one?` | 🔴 未 | 0 / 1 | `p(x.one? { \|v\| v })` ブロックつきの `one?` は spinelean の Ruby にありません |
| `partition` | 🟢 済 | 1 / 1 |  |
| `peek` | 🟢 済 | 1 / 1 |  |
| `peek_values` | 🔴 未 | 0 / 1 | `p(x.peek_values)` 組み込みメソッド `peek_values` は spinelean の Ruby にありません |
| `reduce` | 🟢 済 | 1 / 1 |  |
| `reject` | 🟢 済 | 1 / 1 |  |
| `rewind` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `select` | 🟢 済 | 1 / 1 |  |
| `size` | 🟢 済 | 1 / 1 |  |
| `slice_after` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_before` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_when` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `sort` | 🟡 一部 | 1 / 2 | `p(x.sort { \|v\| v })` 意味論の対象外 |
| `sort_by` | 🟢 済 | 1 / 1 |  |
| `sum` | 🟢 済 | 3 / 3 |  |
| `take` | 🟢 済 | 1 / 1 |  |
| `take_while` | 🟢 済 | 1 / 1 |  |
| `tally` | 🟢 済 | 1 / 1 |  |
| `uniq` | 🟢 済 | 2 / 2 |  |
| `with_index` | 🟢 済 | 1 / 1 |  |
| `with_object` | 🔴 未 | 0 / 1 | `p(x.with_object(1) { \|v\| v })` ブロックつきの `with_object` は spinelean の Ruby にありません |
| `each` | 🟢 済 | 1 / 1 |  |
| `to_a` | 🟢 済 | 1 / 1 |  |
| `entries` | 🟢 済 | 1 / 1 |  |
| `to_h` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_entry` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `reverse_each` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |

</details>

<details><summary><b>Struct</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `==` | 🔴 未 | 0 / 1 | `p(x == S.new(1, 3))` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `[]` | 🔴 未 | 0 / 1 | `p(x[:a])` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `[]=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `all?` | 🔴 未 | 0 / 3 | `p(x.all?)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `any?` | 🔴 未 | 0 / 3 | `p(x.any?)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `chunk` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `chunk_while` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `collect` | 🔴 未 | 0 / 1 | `p(x.collect { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `collect_concat` | 🔴 未 | 0 / 1 | `p(x.collect_concat { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `compact` | 🔴 未 | 0 / 1 | `p(x.compact)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `count` | 🔴 未 | 0 / 3 | `p(x.count)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `cycle` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `deconstruct` | 🔴 未 | 0 / 1 | `p(x.deconstruct)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `deconstruct_keys` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `detect` | 🔴 未 | 0 / 1 | `p(x.detect { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `dig` | 🔴 未 | 0 / 1 | `p(x.dig(:a))` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `drop` | 🔴 未 | 0 / 1 | `p(x.drop(0))` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `drop_while` | 🔴 未 | 0 / 1 | `p(x.drop_while { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `each` | 🔴 未 | 0 / 1 | `p(x.each { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `each_cons` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_entry` | 🔴 未 | 0 / 1 | `p(x.each_entry { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `each_pair` | 🔴 未 | 0 / 1 | `p(x.each_pair { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `each_slice` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_with_index` | 🔴 未 | 0 / 1 | `p(x.each_with_index { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `each_with_object` | 🔴 未 | 0 / 1 | `p(x.each_with_object(S.new(1, 3)) { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `entries` | 🔴 未 | 0 / 1 | `p(x.entries)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?(S.new(1, 3)))` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `filter` | 🔴 未 | 0 / 1 | `p(x.filter { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `filter_map` | 🔴 未 | 0 / 1 | `p(x.filter_map { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `find` | 🔴 未 | 0 / 1 | `p(x.find { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `find_all` | 🔴 未 | 0 / 1 | `p(x.find_all { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `find_index` | 🔴 未 | 0 / 2 | `p(x.find_index(S.new(1, 3)))` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `first` | 🔴 未 | 0 / 2 | `p(x.first)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `flat_map` | 🔴 未 | 0 / 1 | `p(x.flat_map { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `grep` | 🔴 未 | 0 / 1 | `p(x.grep(S.new(1, 3)))` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `grep_v` | 🔴 未 | 0 / 2 | `p(x.grep_v(S.new(1, 3)))` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `group_by` | 🔴 未 | 0 / 1 | `p(x.group_by { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `include?` | 🔴 未 | 0 / 1 | `p(x.include?(S.new(1, 3)))` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `inject` | 🔴 未 | 0 / 1 | `p(x.inject { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `inspect` | 🔴 未 | 0 / 1 | `p(x.inspect)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `lazy` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `length` | 🔴 未 | 0 / 1 | `p(x.length)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `map` | 🔴 未 | 0 / 1 | `p(x.map { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `max` | 🔴 未 | 0 / 3 | `p(x.max)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `max_by` | 🔴 未 | 0 / 1 | `p(x.max_by { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `member?` | 🔴 未 | 0 / 1 | `p(x.member?(S.new(1, 3)))` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `members` | 🔴 未 | 0 / 1 | `p(x.members)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `min` | 🔴 未 | 0 / 3 | `p(x.min)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `min_by` | 🔴 未 | 0 / 1 | `p(x.min_by { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `minmax` | 🔴 未 | 0 / 1 | `p(x.minmax)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `minmax_by` | 🔴 未 | 0 / 1 | `p(x.minmax_by { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `none?` | 🔴 未 | 0 / 3 | `p(x.none?)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `one?` | 🔴 未 | 0 / 3 | `p(x.one?)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `partition` | 🔴 未 | 0 / 1 | `p(x.partition { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `reduce` | 🔴 未 | 0 / 1 | `p(x.reduce { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `reject` | 🔴 未 | 0 / 1 | `p(x.reject { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `reverse_each` | 🔴 未 | 0 / 1 | `p(x.reverse_each { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `select` | 🔴 未 | 0 / 1 | `p(x.select { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `size` | 🔴 未 | 0 / 1 | `p(x.size)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `slice_after` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_before` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_when` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `sort` | 🔴 未 | 0 / 2 | `p(x.sort)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `sort_by` | 🔴 未 | 0 / 1 | `p(x.sort_by { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `sum` | 🔴 未 | 0 / 3 | `p(x.sum)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `take` | 🔴 未 | 0 / 1 | `p(x.take(0))` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `take_while` | 🔴 未 | 0 / 1 | `p(x.take_while { \|v\| v })` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `tally` | 🔴 未 | 0 / 1 | `p(x.tally)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `to_a` | 🔴 未 | 0 / 1 | `p(x.to_a)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `to_h` | 🔴 未 | 0 / 1 | `p(x.to_h)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `to_s` | 🔴 未 | 0 / 1 | `p(x.to_s)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `uniq` | 🔴 未 | 0 / 2 | `p(x.uniq)` `S` は Ruby の組み込みの名前なので、クラス名にできません |
| `values` | 🔴 未 | 0 / 1 | `p(x.values)` `S` は Ruby の組み込みの名前なので、クラス名にできません |

</details>

<details><summary><b>Exception</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `==` | 🔴 未 | 0 / 1 | `p(x == "x")` RuntimeError.new on a built-in class |
| `backtrace` | 🔴 未 | 0 / 1 | `p(x.backtrace)` RuntimeError.new on a built-in class |
| `backtrace_locations` | ⚪ Spinel で動かず | 0 / 0 | `p(x.backtrace_locations)` Spinel: コンパイルできない: spinel: 1 refusal, nothing written |
| `cause` | 🔴 未 | 0 / 1 | `p(x.cause)` RuntimeError.new on a built-in class |
| `detailed_message` | 🔴 未 | 0 / 1 | `p(x.detailed_message)` RuntimeError.new on a built-in class |
| `exception` | 🔴 未 | 0 / 2 | `p(x.exception)` RuntimeError.new on a built-in class |
| `full_message` | ⚪ Spinel で動かず | 0 / 0 | `p(x.full_message)` Spinel: 出力が CRuby と違う |
| `inspect` | 🔴 未 | 0 / 1 | `p(x.inspect)` RuntimeError.new on a built-in class |
| `message` | 🔴 未 | 0 / 1 | `p(x.message)` RuntimeError.new on a built-in class |
| `set_backtrace` | ⚪ Spinel で動かず | 0 / 0 | `p(x.set_backtrace("x"))` Spinel: 出力が CRuby と違う |
| `to_s` | 🔴 未 | 0 / 1 | `p(x.to_s)` RuntimeError.new on a built-in class |

</details>

<details><summary><b>Regexp</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `==` | 🔴 未 | 0 / 1 | `p(x == "hello")` Prism::RegularExpressionNode |
| `===` | 🔴 未 | 0 / 1 | `p(x === "hello")` Prism::RegularExpressionNode |
| `=~` | 🔴 未 | 0 / 1 | `p(x =~ "hello")` Prism::RegularExpressionNode |
| `casefold?` | 🔴 未 | 0 / 1 | `p(x.casefold?)` Prism::RegularExpressionNode |
| `encoding` | 🔴 未 | 0 / 1 | `p(x.encoding)` Prism::RegularExpressionNode |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?("hello"))` Prism::RegularExpressionNode |
| `fixed_encoding?` | 🔴 未 | 0 / 1 | `p(x.fixed_encoding?)` Prism::RegularExpressionNode |
| `inspect` | 🔴 未 | 0 / 1 | `p(x.inspect)` Prism::RegularExpressionNode |
| `match` | 🔴 未 | 0 / 2 | `p(x.match("hello"))` Prism::RegularExpressionNode |
| `match?` | 🔴 未 | 0 / 1 | `p(x.match?("hello"))` Prism::RegularExpressionNode |
| `named_captures` | 🔴 未 | 0 / 1 | `p(x.named_captures)` Prism::RegularExpressionNode |
| `names` | 🔴 未 | 0 / 1 | `p(x.names)` Prism::RegularExpressionNode |
| `options` | 🔴 未 | 0 / 1 | `p(x.options)` Prism::RegularExpressionNode |
| `source` | 🔴 未 | 0 / 1 | `p(x.source)` Prism::RegularExpressionNode |
| `timeout` | 🔴 未 | 0 / 1 | `p(x.timeout)` Prism::RegularExpressionNode |
| `to_s` | 🔴 未 | 0 / 1 | `p(x.to_s)` Prism::RegularExpressionNode |
| `~` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |

</details>

<details><summary><b>MatchData</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `==` | 🔴 未 | 0 / 1 | `p(x == 1)` Prism::RegularExpressionNode |
| `[]` | 🔴 未 | 0 / 2 | `p(x[1])` Prism::RegularExpressionNode |
| `begin` | 🔴 未 | 0 / 1 | `p(x.begin(1))` Prism::RegularExpressionNode |
| `bytebegin` | 🔴 未 | 0 / 1 | `p(x.bytebegin(1))` Prism::RegularExpressionNode |
| `byteend` | 🔴 未 | 0 / 1 | `p(x.byteend(1))` Prism::RegularExpressionNode |
| `byteoffset` | 🔴 未 | 0 / 1 | `p(x.byteoffset(1))` Prism::RegularExpressionNode |
| `captures` | 🔴 未 | 0 / 1 | `p(x.captures)` Prism::RegularExpressionNode |
| `deconstruct` | 🔴 未 | 0 / 1 | `p(x.deconstruct)` Prism::RegularExpressionNode |
| `deconstruct_keys` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `end` | 🔴 未 | 0 / 1 | `p(x.end(1))` Prism::RegularExpressionNode |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?(1))` Prism::RegularExpressionNode |
| `inspect` | 🔴 未 | 0 / 1 | `p(x.inspect)` Prism::RegularExpressionNode |
| `length` | 🔴 未 | 0 / 1 | `p(x.length)` Prism::RegularExpressionNode |
| `match` | 🔴 未 | 0 / 1 | `p(x.match(1))` Prism::RegularExpressionNode |
| `match_length` | 🔴 未 | 0 / 1 | `p(x.match_length(1))` Prism::RegularExpressionNode |
| `named_captures` | 🔴 未 | 0 / 1 | `p(x.named_captures)` Prism::RegularExpressionNode |
| `names` | 🔴 未 | 0 / 1 | `p(x.names)` Prism::RegularExpressionNode |
| `offset` | 🔴 未 | 0 / 1 | `p(x.offset(1))` Prism::RegularExpressionNode |
| `post_match` | 🔴 未 | 0 / 1 | `p(x.post_match)` Prism::RegularExpressionNode |
| `pre_match` | 🔴 未 | 0 / 1 | `p(x.pre_match)` Prism::RegularExpressionNode |
| `regexp` | 🔴 未 | 0 / 1 | `p(x.regexp)` Prism::RegularExpressionNode |
| `size` | 🔴 未 | 0 / 1 | `p(x.size)` Prism::RegularExpressionNode |
| `string` | 🔴 未 | 0 / 1 | `p(x.string)` Prism::RegularExpressionNode |
| `to_a` | 🔴 未 | 0 / 1 | `p(x.to_a)` Prism::RegularExpressionNode |
| `to_s` | 🔴 未 | 0 / 1 | `p(x.to_s)` Prism::RegularExpressionNode |

</details>

<details><summary><b>Complex</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `*` | 🔴 未 | 0 / 1 | `p(x * Complex(3, 4))` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `**` | ⚪ Spinel で動かず | 0 / 0 | `p(x ** Complex(3, 4))` Spinel: 出力が CRuby と違う |
| `+` | 🔴 未 | 0 / 1 | `p(x + Complex(3, 4))` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `+@` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `-` | 🔴 未 | 0 / 1 | `p(x - Complex(3, 4))` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `-@` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `/` | ⚪ Spinel で動かず | 0 / 0 | `p(x / Complex(3, 4))` Spinel: 出力が CRuby と違う |
| `<=>` | 🔴 未 | 0 / 1 | `p(x <=> Complex(3, 4))` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `==` | 🔴 未 | 0 / 1 | `p(x == Complex(3, 4))` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `abs` | 🔴 未 | 0 / 1 | `p(x.abs)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `abs2` | 🔴 未 | 0 / 1 | `p(x.abs2)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `angle` | 🔴 未 | 0 / 1 | `p(x.angle)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `arg` | 🔴 未 | 0 / 1 | `p(x.arg)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `coerce` | 🔴 未 | 0 / 1 | `p(x.coerce(Complex(3, 4)))` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `conj` | 🔴 未 | 0 / 1 | `p(x.conj)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `conjugate` | 🔴 未 | 0 / 1 | `p(x.conjugate)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `denominator` | 🔴 未 | 0 / 1 | `p(x.denominator)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?(Complex(3, 4)))` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `fdiv` | 🔴 未 | 0 / 1 | `p(x.fdiv(Complex(3, 4)))` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `finite?` | 🔴 未 | 0 / 1 | `p(x.finite?)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `imag` | 🔴 未 | 0 / 1 | `p(x.imag)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `imaginary` | 🔴 未 | 0 / 1 | `p(x.imaginary)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `infinite?` | 🔴 未 | 0 / 1 | `p(x.infinite?)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `inspect` | 🔴 未 | 0 / 1 | `p(x.inspect)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `integer?` | 🔴 未 | 0 / 1 | `p(x.integer?)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `magnitude` | 🔴 未 | 0 / 1 | `p(x.magnitude)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `nonzero?` | 🔴 未 | 0 / 1 | `p(x.nonzero?)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `numerator` | 🔴 未 | 0 / 1 | `p(x.numerator)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `phase` | 🔴 未 | 0 / 1 | `p(x.phase)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `polar` | 🔴 未 | 0 / 1 | `p(x.polar)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `quo` | ⚪ Spinel で動かず | 0 / 0 | `p(x.quo(Complex(3, 4)))` Spinel: 出力が CRuby と違う |
| `rationalize` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `real` | 🔴 未 | 0 / 1 | `p(x.real)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `real?` | 🔴 未 | 0 / 1 | `p(x.real?)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `rect` | 🔴 未 | 0 / 1 | `p(x.rect)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `rectangular` | 🔴 未 | 0 / 1 | `p(x.rectangular)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `to_c` | 🔴 未 | 0 / 1 | `p(x.to_c)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `to_f` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_i` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_int` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_r` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_s` | 🔴 未 | 0 / 1 | `p(x.to_s)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |
| `zero?` | 🔴 未 | 0 / 1 | `p(x.zero?)` Kernel のメソッド `Complex` は spinelean の Ruby にありません |

</details>

<details><summary><b>Rational</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `%` | 🔴 未 | 0 / 1 | `p(x % Rational(1, 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `*` | 🔴 未 | 0 / 1 | `p(x * Rational(1, 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `**` | 🔴 未 | 0 / 1 | `p(x ** Rational(1, 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `+` | 🔴 未 | 0 / 1 | `p(x + Rational(1, 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `+@` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `-` | 🔴 未 | 0 / 1 | `p(x - Rational(1, 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `-@` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `/` | 🔴 未 | 0 / 1 | `p(x / Rational(1, 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `<` | 🔴 未 | 0 / 1 | `p(x < Rational(1, 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `<=` | 🔴 未 | 0 / 1 | `p(x <= Rational(1, 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `<=>` | 🔴 未 | 0 / 1 | `p(x <=> Rational(1, 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `==` | 🔴 未 | 0 / 1 | `p(x == Rational(1, 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `>` | 🔴 未 | 0 / 1 | `p(x > Rational(1, 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `>=` | 🔴 未 | 0 / 1 | `p(x >= Rational(1, 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `abs` | 🔴 未 | 0 / 1 | `p(x.abs)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `abs2` | 🔴 未 | 0 / 1 | `p(x.abs2)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `angle` | 🔴 未 | 0 / 1 | `p(x.angle)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `arg` | 🔴 未 | 0 / 1 | `p(x.arg)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `between?` | 🔴 未 | 0 / 1 | `p(x.between?(Rational(1, 2), 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `ceil` | 🔴 未 | 0 / 2 | `p(x.ceil)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `clamp` | 🔴 未 | 0 / 1 | `p(x.clamp(Rational(1, 2), 2))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `coerce` | 🔴 未 | 0 / 1 | `p(x.coerce(Rational(1, 2)))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `conj` | 🔴 未 | 0 / 1 | `p(x.conj)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `conjugate` | 🔴 未 | 0 / 1 | `p(x.conjugate)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `denominator` | 🔴 未 | 0 / 1 | `p(x.denominator)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `div` | 🔴 未 | 0 / 1 | `p(x.div(Rational(1, 2)))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `divmod` | 🔴 未 | 0 / 1 | `p(x.divmod(Rational(1, 2)))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?(Rational(1, 2)))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `fdiv` | 🔴 未 | 0 / 1 | `p(x.fdiv(Rational(1, 2)))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `finite?` | 🔴 未 | 0 / 1 | `p(x.finite?)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `floor` | 🔴 未 | 0 / 2 | `p(x.floor)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `i` | ⚪ Spinel で動かず | 0 / 0 | `p(x.i)` Spinel: 出力が CRuby と違う |
| `imag` | 🔴 未 | 0 / 1 | `p(x.imag)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `imaginary` | 🔴 未 | 0 / 1 | `p(x.imaginary)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `infinite?` | 🔴 未 | 0 / 1 | `p(x.infinite?)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `inspect` | 🔴 未 | 0 / 1 | `p(x.inspect)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `integer?` | 🔴 未 | 0 / 1 | `p(x.integer?)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `magnitude` | 🔴 未 | 0 / 1 | `p(x.magnitude)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `modulo` | 🔴 未 | 0 / 1 | `p(x.modulo(Rational(1, 2)))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `negative?` | 🔴 未 | 0 / 1 | `p(x.negative?)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `nonzero?` | 🔴 未 | 0 / 1 | `p(x.nonzero?)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `numerator` | 🔴 未 | 0 / 1 | `p(x.numerator)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `phase` | 🔴 未 | 0 / 1 | `p(x.phase)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `polar` | 🔴 未 | 0 / 1 | `p(x.polar)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `positive?` | 🔴 未 | 0 / 1 | `p(x.positive?)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `quo` | 🔴 未 | 0 / 1 | `p(x.quo(Rational(1, 2)))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `rationalize` | 🔴 未 | 0 / 2 | `p(x.rationalize)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `real` | 🔴 未 | 0 / 1 | `p(x.real)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `real?` | 🔴 未 | 0 / 1 | `p(x.real?)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `rect` | 🔴 未 | 0 / 1 | `p(x.rect)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `rectangular` | 🔴 未 | 0 / 1 | `p(x.rectangular)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `remainder` | 🔴 未 | 0 / 1 | `p(x.remainder(Rational(1, 2)))` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `round` | 🔴 未 | 0 / 2 | `p(x.round)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `step` | ⚪ Spinel で動かず | 0 / 0 | `p(x.step)` Spinel: NoMethodError |
| `to_c` | ⚪ Spinel で動かず | 0 / 0 | `p(x.to_c)` Spinel: 出力が CRuby と違う |
| `to_f` | 🔴 未 | 0 / 1 | `p(x.to_f)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `to_i` | 🔴 未 | 0 / 1 | `p(x.to_i)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `to_int` | 🔴 未 | 0 / 1 | `p(x.to_int)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `to_r` | 🔴 未 | 0 / 1 | `p(x.to_r)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `to_s` | 🔴 未 | 0 / 1 | `p(x.to_s)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `truncate` | 🔴 未 | 0 / 2 | `p(x.truncate)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |
| `zero?` | 🔴 未 | 0 / 1 | `p(x.zero?)` Kernel のメソッド `Rational` は spinelean の Ruby にありません |

</details>

<details><summary><b>Set</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `&` | 🔴 未 | 0 / 1 | `p(x & Set[2, 4])` constant method Set.[] |
| `+` | 🔴 未 | 0 / 1 | `p(x + Set[2, 4])` constant method Set.[] |
| `-` | 🔴 未 | 0 / 1 | `p(x - Set[2, 4])` constant method Set.[] |
| `<` | 🔴 未 | 0 / 1 | `p(x < Set[2, 4])` constant method Set.[] |
| `<<` | 🔴 未 | 0 / 1 | `p(x << Set[2, 4])` constant method Set.[] |
| `<=` | 🔴 未 | 0 / 1 | `p(x <= Set[2, 4])` constant method Set.[] |
| `<=>` | 🔴 未 | 0 / 1 | `p(x <=> Set[2, 4])` constant method Set.[] |
| `==` | 🔴 未 | 0 / 1 | `p(x == Set[2, 4])` constant method Set.[] |
| `===` | 🔴 未 | 0 / 1 | `p(x === Set[2, 4])` constant method Set.[] |
| `>` | 🔴 未 | 0 / 1 | `p(x > Set[2, 4])` constant method Set.[] |
| `>=` | 🔴 未 | 0 / 1 | `p(x >= Set[2, 4])` constant method Set.[] |
| `^` | 🔴 未 | 0 / 1 | `p(x ^ Set[2, 4])` constant method Set.[] |
| `add` | 🔴 未 | 0 / 1 | `p(x.add(Set[2, 4]))` constant method Set.[] |
| `add?` | 🔴 未 | 0 / 1 | `p(x.add?(Set[2, 4]))` constant method Set.[] |
| `all?` | 🔴 未 | 0 / 3 | `p(x.all?)` constant method Set.[] |
| `any?` | 🔴 未 | 0 / 2 | `p(x.any?)` constant method Set.[] |
| `chunk` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `chunk_while` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `classify` | 🔴 未 | 0 / 1 | `p(x.classify { \|v\| v })` constant method Set.[] |
| `clear` | 🔴 未 | 0 / 1 | `p(x.clear)` constant method Set.[] |
| `collect` | 🔴 未 | 0 / 1 | `p(x.collect { \|v\| v })` constant method Set.[] |
| `collect!` | 🔴 未 | 0 / 1 | `p(x.collect! { \|v\| v })` constant method Set.[] |
| `collect_concat` | 🔴 未 | 0 / 1 | `p(x.collect_concat { \|v\| v })` constant method Set.[] |
| `compact` | 🔴 未 | 0 / 1 | `p(x.compact)` constant method Set.[] |
| `compare_by_identity` | ⚪ Spinel で動かず | 0 / 0 | `p(x.compare_by_identity)` Spinel: コンパイルできない: spinel: /home/user/spinelean/build/feature-probe/p1127_0.rb:1: a value  |
| `compare_by_identity?` | 🔴 未 | 0 / 1 | `p(x.compare_by_identity?)` constant method Set.[] |
| `count` | 🔴 未 | 0 / 3 | `p(x.count)` constant method Set.[] |
| `cycle` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `delete` | 🔴 未 | 0 / 1 | `p(x.delete(Set[2, 4]))` constant method Set.[] |
| `delete?` | 🔴 未 | 0 / 1 | `p(x.delete?(Set[2, 4]))` constant method Set.[] |
| `delete_if` | 🔴 未 | 0 / 1 | `p(x.delete_if { \|v\| v })` constant method Set.[] |
| `detect` | 🔴 未 | 0 / 1 | `p(x.detect { \|v\| v })` constant method Set.[] |
| `difference` | 🔴 未 | 0 / 1 | `p(x.difference(Set[2, 4]))` constant method Set.[] |
| `disjoint?` | 🔴 未 | 0 / 1 | `p(x.disjoint?(Set[2, 4]))` constant method Set.[] |
| `divide` | 🔴 未 | 0 / 1 | `p(x.divide { \|v\| v })` constant method Set.[] |
| `drop` | 🔴 未 | 0 / 1 | `p(x.drop(2))` constant method Set.[] |
| `drop_while` | 🔴 未 | 0 / 1 | `p(x.drop_while { \|v\| v })` constant method Set.[] |
| `each` | 🔴 未 | 0 / 1 | `p(x.each { \|v\| v })` constant method Set.[] |
| `each_cons` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_entry` | 🔴 未 | 0 / 1 | `p(x.each_entry { \|v\| v })` constant method Set.[] |
| `each_slice` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_with_index` | 🔴 未 | 0 / 1 | `p(x.each_with_index { \|v\| v })` constant method Set.[] |
| `each_with_object` | 🔴 未 | 0 / 1 | `p(x.each_with_object(Set[2, 4]) { \|v\| v })` constant method Set.[] |
| `empty?` | 🔴 未 | 0 / 1 | `p(x.empty?)` constant method Set.[] |
| `entries` | 🔴 未 | 0 / 1 | `p(x.entries)` constant method Set.[] |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?(Set[2, 4]))` constant method Set.[] |
| `filter` | 🔴 未 | 0 / 1 | `p(x.filter { \|v\| v })` constant method Set.[] |
| `filter!` | 🔴 未 | 0 / 1 | `p(x.filter! { \|v\| v })` constant method Set.[] |
| `filter_map` | 🔴 未 | 0 / 1 | `p(x.filter_map { \|v\| v })` constant method Set.[] |
| `find` | 🔴 未 | 0 / 1 | `p(x.find { \|v\| v })` constant method Set.[] |
| `find_all` | 🔴 未 | 0 / 1 | `p(x.find_all { \|v\| v })` constant method Set.[] |
| `find_index` | 🔴 未 | 0 / 1 | `p(x.find_index { \|v\| v })` constant method Set.[] |
| `first` | 🔴 未 | 0 / 2 | `p(x.first)` constant method Set.[] |
| `flat_map` | 🔴 未 | 0 / 1 | `p(x.flat_map { \|v\| v })` constant method Set.[] |
| `flatten` | 🔴 未 | 0 / 1 | `p(x.flatten)` constant method Set.[] |
| `flatten!` | 🔴 未 | 0 / 1 | `p(x.flatten!)` constant method Set.[] |
| `grep` | 🔴 未 | 0 / 2 | `p(x.grep(Set[2, 4]))` constant method Set.[] |
| `grep_v` | 🔴 未 | 0 / 2 | `p(x.grep_v(Set[2, 4]))` constant method Set.[] |
| `group_by` | 🔴 未 | 0 / 1 | `p(x.group_by { \|v\| v })` constant method Set.[] |
| `include?` | 🔴 未 | 0 / 1 | `p(x.include?(Set[2, 4]))` constant method Set.[] |
| `inject` | 🔴 未 | 0 / 1 | `p(x.inject { \|v\| v })` constant method Set.[] |
| `inspect` | 🔴 未 | 0 / 1 | `p(x.inspect)` constant method Set.[] |
| `intersect?` | 🔴 未 | 0 / 1 | `p(x.intersect?(Set[2, 4]))` constant method Set.[] |
| `intersection` | 🔴 未 | 0 / 1 | `p(x.intersection(Set[2, 4]))` constant method Set.[] |
| `join` | 🔴 未 | 0 / 1 | `p(x.join)` constant method Set.[] |
| `keep_if` | 🔴 未 | 0 / 1 | `p(x.keep_if { \|v\| v })` constant method Set.[] |
| `lazy` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `length` | 🔴 未 | 0 / 1 | `p(x.length)` constant method Set.[] |
| `map` | 🔴 未 | 0 / 1 | `p(x.map { \|v\| v })` constant method Set.[] |
| `map!` | 🔴 未 | 0 / 1 | `p(x.map! { \|v\| v })` constant method Set.[] |
| `max` | 🔴 未 | 0 / 3 | `p(x.max)` constant method Set.[] |
| `max_by` | 🔴 未 | 0 / 1 | `p(x.max_by { \|v\| v })` constant method Set.[] |
| `member?` | 🔴 未 | 0 / 1 | `p(x.member?(Set[2, 4]))` constant method Set.[] |
| `min` | 🔴 未 | 0 / 3 | `p(x.min)` constant method Set.[] |
| `min_by` | 🔴 未 | 0 / 1 | `p(x.min_by { \|v\| v })` constant method Set.[] |
| `minmax` | 🔴 未 | 0 / 1 | `p(x.minmax)` constant method Set.[] |
| `minmax_by` | 🔴 未 | 0 / 1 | `p(x.minmax_by { \|v\| v })` constant method Set.[] |
| `none?` | 🔴 未 | 0 / 2 | `p(x.none?)` constant method Set.[] |
| `one?` | 🔴 未 | 0 / 2 | `p(x.one?)` constant method Set.[] |
| `partition` | 🔴 未 | 0 / 1 | `p(x.partition { \|v\| v })` constant method Set.[] |
| `proper_subset?` | 🔴 未 | 0 / 1 | `p(x.proper_subset?(Set[2, 4]))` constant method Set.[] |
| `proper_superset?` | 🔴 未 | 0 / 1 | `p(x.proper_superset?(Set[2, 4]))` constant method Set.[] |
| `reduce` | 🔴 未 | 0 / 1 | `p(x.reduce { \|v\| v })` constant method Set.[] |
| `reject` | 🔴 未 | 0 / 1 | `p(x.reject { \|v\| v })` constant method Set.[] |
| `reject!` | 🔴 未 | 0 / 1 | `p(x.reject! { \|v\| v })` constant method Set.[] |
| `replace` | 🔴 未 | 0 / 1 | `p(x.replace(Set[2, 4]))` constant method Set.[] |
| `reset` | 🔴 未 | 0 / 1 | `p(x.reset)` constant method Set.[] |
| `reverse_each` | 🔴 未 | 0 / 1 | `p(x.reverse_each { \|v\| v })` constant method Set.[] |
| `select` | 🔴 未 | 0 / 1 | `p(x.select { \|v\| v })` constant method Set.[] |
| `select!` | 🔴 未 | 0 / 1 | `p(x.select! { \|v\| v })` constant method Set.[] |
| `size` | 🔴 未 | 0 / 1 | `p(x.size)` constant method Set.[] |
| `slice_after` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_before` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_when` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `sort` | 🔴 未 | 0 / 2 | `p(x.sort)` constant method Set.[] |
| `sort_by` | 🔴 未 | 0 / 1 | `p(x.sort_by { \|v\| v })` constant method Set.[] |
| `subset?` | 🔴 未 | 0 / 1 | `p(x.subset?(Set[2, 4]))` constant method Set.[] |
| `subtract` | 🔴 未 | 0 / 1 | `p(x.subtract(Set[2, 4]))` constant method Set.[] |
| `sum` | 🔴 未 | 0 / 3 | `p(x.sum)` constant method Set.[] |
| `superset?` | 🔴 未 | 0 / 1 | `p(x.superset?(Set[2, 4]))` constant method Set.[] |
| `take` | 🔴 未 | 0 / 1 | `p(x.take(2))` constant method Set.[] |
| `take_while` | 🔴 未 | 0 / 1 | `p(x.take_while { \|v\| v })` constant method Set.[] |
| `tally` | 🔴 未 | 0 / 1 | `p(x.tally)` constant method Set.[] |
| `to_a` | 🔴 未 | 0 / 1 | `p(x.to_a)` constant method Set.[] |
| `to_h` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_s` | 🔴 未 | 0 / 1 | `p(x.to_s)` constant method Set.[] |
| `union` | 🔴 未 | 0 / 1 | `p(x.union(Set[2, 4]))` constant method Set.[] |
| `uniq` | 🔴 未 | 0 / 2 | `p(x.uniq)` constant method Set.[] |
| `\|` | 🔴 未 | 0 / 1 | `p(x \| Set[2, 4])` constant method Set.[] |

</details>

<details><summary><b>Time</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `+` | 🔴 未 | 0 / 1 | `p(x + 2)` constant method Time.at |
| `-` | 🔴 未 | 0 / 1 | `p(x - Time.at(100).utc)` constant method Time.at |
| `<=>` | 🔴 未 | 0 / 1 | `p(x <=> Time.at(100).utc)` constant method Time.at |
| `asctime` | 🔴 未 | 0 / 1 | `p(x.asctime)` constant method Time.at |
| `ceil` | 🔴 未 | 0 / 2 | `p(x.ceil)` constant method Time.at |
| `ctime` | 🔴 未 | 0 / 1 | `p(x.ctime)` constant method Time.at |
| `day` | 🔴 未 | 0 / 1 | `p(x.day)` constant method Time.at |
| `deconstruct_keys` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `dst?` | 🔴 未 | 0 / 1 | `p(x.dst?)` constant method Time.at |
| `eql?` | 🔴 未 | 0 / 1 | `p(x.eql?(Time.at(100).utc))` constant method Time.at |
| `floor` | 🔴 未 | 0 / 2 | `p(x.floor)` constant method Time.at |
| `friday?` | 🔴 未 | 0 / 1 | `p(x.friday?)` constant method Time.at |
| `getgm` | 🔴 未 | 0 / 1 | `p(x.getgm)` constant method Time.at |
| `getlocal` | 🔴 未 | 0 / 2 | `p(x.getlocal)` constant method Time.at |
| `getutc` | 🔴 未 | 0 / 1 | `p(x.getutc)` constant method Time.at |
| `gmt?` | 🔴 未 | 0 / 1 | `p(x.gmt?)` constant method Time.at |
| `gmt_offset` | 🔴 未 | 0 / 1 | `p(x.gmt_offset)` constant method Time.at |
| `gmtime` | 🔴 未 | 0 / 1 | `p(x.gmtime)` constant method Time.at |
| `gmtoff` | 🔴 未 | 0 / 1 | `p(x.gmtoff)` constant method Time.at |
| `hour` | 🔴 未 | 0 / 1 | `p(x.hour)` constant method Time.at |
| `inspect` | 🔴 未 | 0 / 1 | `p(x.inspect)` constant method Time.at |
| `isdst` | 🔴 未 | 0 / 1 | `p(x.isdst)` constant method Time.at |
| `iso8601` | 🔴 未 | 0 / 2 | `p(x.iso8601)` constant method Time.at |
| `localtime` | 🔴 未 | 0 / 2 | `p(x.localtime)` constant method Time.at |
| `mday` | 🔴 未 | 0 / 1 | `p(x.mday)` constant method Time.at |
| `min` | 🔴 未 | 0 / 1 | `p(x.min)` constant method Time.at |
| `mon` | 🔴 未 | 0 / 1 | `p(x.mon)` constant method Time.at |
| `monday?` | 🔴 未 | 0 / 1 | `p(x.monday?)` constant method Time.at |
| `month` | 🔴 未 | 0 / 1 | `p(x.month)` constant method Time.at |
| `nsec` | 🔴 未 | 0 / 1 | `p(x.nsec)` constant method Time.at |
| `round` | 🔴 未 | 0 / 2 | `p(x.round)` constant method Time.at |
| `saturday?` | 🔴 未 | 0 / 1 | `p(x.saturday?)` constant method Time.at |
| `sec` | 🔴 未 | 0 / 1 | `p(x.sec)` constant method Time.at |
| `strftime` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `subsec` | 🔴 未 | 0 / 1 | `p(x.subsec)` constant method Time.at |
| `sunday?` | 🔴 未 | 0 / 1 | `p(x.sunday?)` constant method Time.at |
| `thursday?` | 🔴 未 | 0 / 1 | `p(x.thursday?)` constant method Time.at |
| `to_a` | 🔴 未 | 0 / 1 | `p(x.to_a)` constant method Time.at |
| `to_f` | 🔴 未 | 0 / 1 | `p(x.to_f)` constant method Time.at |
| `to_i` | 🔴 未 | 0 / 1 | `p(x.to_i)` constant method Time.at |
| `to_r` | 🔴 未 | 0 / 1 | `p(x.to_r)` constant method Time.at |
| `to_s` | 🔴 未 | 0 / 1 | `p(x.to_s)` constant method Time.at |
| `tuesday?` | 🔴 未 | 0 / 1 | `p(x.tuesday?)` constant method Time.at |
| `tv_nsec` | 🔴 未 | 0 / 1 | `p(x.tv_nsec)` constant method Time.at |
| `tv_sec` | 🔴 未 | 0 / 1 | `p(x.tv_sec)` constant method Time.at |
| `tv_usec` | 🔴 未 | 0 / 1 | `p(x.tv_usec)` constant method Time.at |
| `usec` | 🔴 未 | 0 / 1 | `p(x.usec)` constant method Time.at |
| `utc` | 🔴 未 | 0 / 1 | `p(x.utc)` constant method Time.at |
| `utc?` | 🔴 未 | 0 / 1 | `p(x.utc?)` constant method Time.at |
| `utc_offset` | 🔴 未 | 0 / 1 | `p(x.utc_offset)` constant method Time.at |
| `wday` | 🔴 未 | 0 / 1 | `p(x.wday)` constant method Time.at |
| `wednesday?` | 🔴 未 | 0 / 1 | `p(x.wednesday?)` constant method Time.at |
| `xmlschema` | 🔴 未 | 0 / 2 | `p(x.xmlschema)` constant method Time.at |
| `yday` | 🔴 未 | 0 / 1 | `p(x.yday)` constant method Time.at |
| `year` | 🔴 未 | 0 / 1 | `p(x.year)` constant method Time.at |
| `zone` | 🔴 未 | 0 / 1 | `p(x.zone)` constant method Time.at |
| `<` | 🔴 未 | 0 / 1 | `p(x < Time.at(100).utc)` constant method Time.at |
| `<=` | 🔴 未 | 0 / 1 | `p(x <= Time.at(100).utc)` constant method Time.at |
| `==` | 🔴 未 | 0 / 1 | `p(x == Time.at(100).utc)` constant method Time.at |
| `>` | 🔴 未 | 0 / 1 | `p(x > Time.at(100).utc)` constant method Time.at |
| `>=` | 🔴 未 | 0 / 1 | `p(x >= Time.at(100).utc)` constant method Time.at |
| `between?` | 🔴 未 | 0 / 1 | `p(x.between?(Time.at(100).utc, Time.at(100).utc))` constant method Time.at |
| `clamp` | 🔴 未 | 0 / 1 | `p(x.clamp(Time.at(100).utc, Time.at(100).utc))` constant method Time.at |
| `httpdate` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `rfc2822` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `rfc822` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_date` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_datetime` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_time` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |

</details>

<details><summary><b>StringIO</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `<<` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `all?` | 🔴 未 | 0 / 3 | `p(x.all?)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `any?` | 🔴 未 | 0 / 3 | `p(x.any?)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `binmode` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `chunk` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `chunk_while` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `close` | 🔴 未 | 0 / 1 | `p(x.close)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `close_read` | ⚪ Spinel で動かず | 0 / 0 | `p(x.close_read)` Spinel: NoMethodError |
| `close_write` | ⚪ Spinel で動かず | 0 / 0 | `p(x.close_write)` Spinel: NoMethodError |
| `closed?` | 🔴 未 | 0 / 1 | `p(x.closed?)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `closed_read?` | ⚪ Spinel で動かず | 0 / 0 | `p(x.closed_read?)` Spinel: NoMethodError |
| `closed_write?` | ⚪ Spinel で動かず | 0 / 0 | `p(x.closed_write?)` Spinel: NoMethodError |
| `collect` | 🔴 未 | 0 / 1 | `p(x.collect { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `collect_concat` | 🔴 未 | 0 / 1 | `p(x.collect_concat { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `compact` | 🔴 未 | 0 / 1 | `p(x.compact)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `count` | 🔴 未 | 0 / 3 | `p(x.count)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `cycle` | 🔴 未 | 0 / 1 | `p(x.cycle(2) { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `detect` | 🔴 未 | 0 / 1 | `p(x.detect { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `drop` | 🔴 未 | 0 / 1 | `p(x.drop(2))` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `drop_while` | 🔴 未 | 0 / 1 | `p(x.drop_while { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `each` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_byte` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_char` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_codepoint` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_cons` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_entry` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_line` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_slice` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_with_index` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `each_with_object` | 🔴 未 | 0 / 1 | `p(x.each_with_object("ab") { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `entries` | 🔴 未 | 0 / 1 | `p(x.entries)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `eof` | 🔴 未 | 0 / 1 | `p(x.eof)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `eof?` | 🔴 未 | 0 / 1 | `p(x.eof?)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `external_encoding` | ⚪ Spinel で動かず | 0 / 0 | `p(x.external_encoding)` Spinel: NoMethodError |
| `fileno` | ⚪ Spinel で動かず | 0 / 0 | `p(x.fileno)` Spinel: 出力が CRuby と違う |
| `filter` | 🔴 未 | 0 / 1 | `p(x.filter { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `filter_map` | 🔴 未 | 0 / 1 | `p(x.filter_map { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `find` | 🔴 未 | 0 / 1 | `p(x.find { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `find_all` | 🔴 未 | 0 / 1 | `p(x.find_all { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `find_index` | 🔴 未 | 0 / 1 | `p(x.find_index { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `first` | 🔴 未 | 0 / 2 | `p(x.first)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `flat_map` | 🔴 未 | 0 / 1 | `p(x.flat_map { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `flush` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `fsync` | 🔴 未 | 0 / 1 | `p(x.fsync)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `getbyte` | 🔴 未 | 0 / 1 | `p(x.getbyte)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `getc` | 🔴 未 | 0 / 1 | `p(x.getc)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `gets` | 🔴 未 | 0 / 2 | `p(x.gets)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `grep` | 🔴 未 | 0 / 1 | `p(x.grep("ab"))` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `grep_v` | 🔴 未 | 0 / 2 | `p(x.grep_v("ab"))` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `group_by` | 🔴 未 | 0 / 1 | `p(x.group_by { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `include?` | 🔴 未 | 0 / 1 | `p(x.include?("ab"))` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `inject` | 🔴 未 | 0 / 2 | `p(x.inject("ab"))` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `internal_encoding` | ⚪ Spinel で動かず | 0 / 0 | `p(x.internal_encoding)` Spinel: NoMethodError |
| `isatty` | 🔴 未 | 0 / 1 | `p(x.isatty)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `lazy` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `length` | 🔴 未 | 0 / 1 | `p(x.length)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `lineno` | 🔴 未 | 0 / 1 | `p(x.lineno)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `lineno=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `map` | 🔴 未 | 0 / 1 | `p(x.map { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `max` | 🔴 未 | 0 / 2 | `p(x.max)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `max_by` | 🔴 未 | 0 / 1 | `p(x.max_by { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `member?` | 🔴 未 | 0 / 1 | `p(x.member?("ab"))` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `min` | 🔴 未 | 0 / 2 | `p(x.min)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `min_by` | 🔴 未 | 0 / 1 | `p(x.min_by { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `minmax` | ⚪ Spinel で動かず | 0 / 0 | `p(x.minmax)` Spinel: NoMethodError |
| `minmax_by` | 🔴 未 | 0 / 1 | `p(x.minmax_by { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `none?` | 🔴 未 | 0 / 3 | `p(x.none?)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `one?` | 🔴 未 | 0 / 3 | `p(x.one?)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `partition` | 🔴 未 | 0 / 1 | `p(x.partition { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `pid` | ⚪ Spinel で動かず | 0 / 0 | `p(x.pid)` Spinel: 出力が CRuby と違う |
| `pos` | 🔴 未 | 0 / 1 | `p(x.pos)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `pos=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `putc` | 🔴 未 | 0 / 1 | `p(x.putc("ab"))` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `read` | 🔴 未 | 0 / 2 | `p(x.read)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `readbyte` | 🔴 未 | 0 / 1 | `p(x.readbyte)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `readchar` | 🔴 未 | 0 / 1 | `p(x.readchar)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `readline` | 🔴 未 | 0 / 2 | `p(x.readline)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `readlines` | 🔴 未 | 0 / 2 | `p(x.readlines)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `reduce` | 🔴 未 | 0 / 2 | `p(x.reduce("ab"))` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `reject` | 🔴 未 | 0 / 1 | `p(x.reject { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `reopen` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `reverse_each` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `rewind` | 🔴 未 | 0 / 1 | `p(x.rewind)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `seek` | 🔴 未 | 0 / 2 | `p(x.seek(2))` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `select` | 🔴 未 | 0 / 1 | `p(x.select { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `set_encoding` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `size` | 🔴 未 | 0 / 1 | `p(x.size)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `slice_after` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_before` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `slice_when` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `sort` | 🔴 未 | 0 / 1 | `p(x.sort)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `sort_by` | 🔴 未 | 0 / 1 | `p(x.sort_by { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `string` | 🔴 未 | 0 / 1 | `p(x.string)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `string=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `sum` | 🔴 未 | 0 / 2 | `p(x.sum("ab"))` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `sync` | 🔴 未 | 0 / 1 | `p(x.sync)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `sync=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `take` | 🔴 未 | 0 / 1 | `p(x.take(2))` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `take_while` | 🔴 未 | 0 / 1 | `p(x.take_while { \|v\| v })` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `tally` | 🔴 未 | 0 / 1 | `p(x.tally)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `tell` | 🔴 未 | 0 / 1 | `p(x.tell)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `to_a` | 🔴 未 | 0 / 1 | `p(x.to_a)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `to_h` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `truncate` | 🔴 未 | 0 / 1 | `p(x.truncate(2))` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `tty?` | 🔴 未 | 0 / 1 | `p(x.tty?)` Kernel のメソッド `require` は spinelean の Ruby にありません |
| `ungetbyte` | ⚪ Spinel で動かず | 0 / 0 | `p(x.ungetbyte("ab"))` Spinel: NoMethodError |
| `ungetc` | ⚪ Spinel で動かず | 0 / 0 | `p(x.ungetc("ab"))` Spinel: NoMethodError |
| `uniq` | 🔴 未 | 0 / 2 | `p(x.uniq)` Kernel のメソッド `require` は spinelean の Ruby にありません |

</details>

<details><summary><b>Math</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `sqrt` | 🔴 未 | 0 / 1 | `p(Math.sqrt(2.0))` constant method Math.sqrt |
| `cbrt` | 🔴 未 | 0 / 1 | `p(Math.cbrt(2.0))` constant method Math.cbrt |
| `sin` | 🔴 未 | 0 / 1 | `p(Math.sin(2.0))` constant method Math.sin |
| `cos` | 🔴 未 | 0 / 1 | `p(Math.cos(2.0))` constant method Math.cos |
| `tan` | 🔴 未 | 0 / 1 | `p(Math.tan(2.0))` constant method Math.tan |
| `asin` | 🔴 未 | 0 / 1 | `p(Math.asin(1))` constant method Math.asin |
| `acos` | 🔴 未 | 0 / 1 | `p(Math.acos(1))` constant method Math.acos |
| `atan` | 🔴 未 | 0 / 1 | `p(Math.atan(2.0))` constant method Math.atan |
| `atan2` | 🔴 未 | 0 / 1 | `p(Math.atan2(2.0, 4))` constant method Math.atan2 |
| `sinh` | ⚪ Spinel で動かず | 0 / 0 | `p(Math.sinh(2.0))` Spinel: 出力が CRuby と違う |
| `cosh` | 🔴 未 | 0 / 1 | `p(Math.cosh(2.0))` constant method Math.cosh |
| `tanh` | 🔴 未 | 0 / 1 | `p(Math.tanh(2.0))` constant method Math.tanh |
| `asinh` | 🔴 未 | 0 / 1 | `p(Math.asinh(2.0))` constant method Math.asinh |
| `acosh` | ⚪ Spinel で動かず | 0 / 0 | `p(Math.acosh(2.0))` Spinel: 出力が CRuby と違う |
| `atanh` | 🔴 未 | 0 / 1 | `p(Math.atanh(1))` constant method Math.atanh |
| `log` | 🔴 未 | 0 / 2 | `p(Math.log(2.0))` constant method Math.log |
| `log2` | 🔴 未 | 0 / 1 | `p(Math.log2(2.0))` constant method Math.log2 |
| `log10` | 🔴 未 | 0 / 1 | `p(Math.log10(2.0))` constant method Math.log10 |
| `exp` | 🔴 未 | 0 / 1 | `p(Math.exp(2.0))` constant method Math.exp |
| `hypot` | 🔴 未 | 0 / 1 | `p(Math.hypot(2.0, 4))` constant method Math.hypot |
| `ldexp` | 🔴 未 | 0 / 1 | `p(Math.ldexp(2.0, 4))` constant method Math.ldexp |
| `frexp` | 🔴 未 | 0 / 1 | `p(Math.frexp(2.0))` constant method Math.frexp |
| `erf` | 🔴 未 | 0 / 1 | `p(Math.erf(2.0))` constant method Math.erf |
| `erfc` | ⚪ Spinel で動かず | 0 / 0 | `p(Math.erfc(2.0))` Spinel: 出力が CRuby と違う |
| `gamma` | 🔴 未 | 0 / 1 | `p(Math.gamma(2.0))` constant method Math.gamma |
| `lgamma` | 🔴 未 | 0 / 1 | `p(Math.lgamma(2.0))` constant method Math.lgamma |

</details>

<details><summary><b>Marshal</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `dump` | 🔴 未 | 0 / 1 | `p(Marshal.dump([1, 2]))` constant method Marshal.dump |
| `load` | 🔴 未 | 0 / 1 | `p(Marshal.load(Marshal.dump(1)))` constant method Marshal.dump |

</details>

<details><summary><b>Mutex</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `lock` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `locked?` | 🔴 未 | 0 / 1 | `p(x.locked?)` Mutex.new on a built-in class |
| `owned?` | 🔴 未 | 0 / 1 | `p(x.owned?)` Mutex.new on a built-in class |
| `sleep` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `synchronize` | 🔴 未 | 0 / 1 | `p(x.synchronize { \|v\| v })` Mutex.new on a built-in class |
| `try_lock` | 🔴 未 | 0 / 1 | `p(x.try_lock)` Mutex.new on a built-in class |
| `unlock` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |

</details>

<details><summary><b>Queue</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `<<` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `clear` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `close` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `closed?` | 🔴 未 | 0 / 1 | `p(x.closed?)` Queue.new on a built-in class |
| `deq` | ⚪ Spinel で動かず | 0 / 0 | `p(x.deq)` Spinel: ThreadError |
| `empty?` | ⚪ Spinel で動かず | 0 / 0 | `p(x.empty?)` Spinel: 出力が CRuby と違う |
| `enq` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `length` | ⚪ Spinel で動かず | 0 / 0 | `p(x.length)` Spinel: 出力が CRuby と違う |
| `marshal_dump` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `num_waiting` | 🔴 未 | 0 / 1 | `p(x.num_waiting)` Queue.new on a built-in class |
| `pop` | ⚪ Spinel で動かず | 0 / 0 | `p(x.pop)` Spinel: ThreadError |
| `push` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `shift` | ⚪ Spinel で動かず | 0 / 0 | `p(x.shift)` Spinel: ThreadError |
| `size` | ⚪ Spinel で動かず | 0 / 0 | `p(x.size)` Spinel: 出力が CRuby と違う |

</details>

<details><summary><b>ConditionVariable</b> — <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `broadcast` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `marshal_dump` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `signal` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `wait` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |

</details>

<details><summary><b>Fiber</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `alive?` | 🔴 未 | 0 / 1 | `p(x.alive?)` block on a constant |
| `backtrace` | ⚪ Spinel で動かず | 0 / 0 | `p(x.backtrace)` Spinel: コンパイルできない: spinel: 1 refusal, nothing written |
| `backtrace_locations` | ⚪ Spinel で動かず | 0 / 0 | `p(x.backtrace_locations)` Spinel: コンパイルできない: spinel: 1 refusal, nothing written |
| `blocking?` | 🔴 未 | 0 / 1 | `p(x.blocking?)` block on a constant |
| `inspect` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `kill` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `raise` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `storage` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `storage=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `to_s` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |

</details>

<details><summary><b>Thread</b> 0.0% <code>░░░░░░░░░░</code></summary>

| メソッド | 状態 | 一致 / 試した数 | 止まったところ |
| --- | --- | :---: | --- |
| `[]` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `[]=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `abort_on_exception` | ⚪ Spinel で動かず | 0 / 0 | `p(x.abort_on_exception)` Spinel: コンパイルできない: spinel: 1 refusal, nothing written |
| `abort_on_exception=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `add_trace_func` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `alive?` | 🔴 未 | 0 / 1 | `p(x.alive?)` block on a constant |
| `fetch` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `group` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `inspect` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `join` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `key?` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `keys` | 🔴 未 | 0 / 1 | `p(x.keys)` block on a constant |
| `kill` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `name` | 🔴 未 | 0 / 1 | `p(x.name)` block on a constant |
| `name=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `native_thread_id` | ⚪ Spinel で動かず | 0 / 0 | `p(x.native_thread_id)` Spinel: コンパイルできない: spinel: 1 refusal, nothing written |
| `priority` | 🔴 未 | 0 / 1 | `p(x.priority)` block on a constant |
| `priority=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `report_on_exception` | 🔴 未 | 0 / 1 | `p(x.report_on_exception)` block on a constant |
| `report_on_exception=` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `run` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `set_trace_func` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `status` | 🔴 未 | 0 / 1 | `p(x.status)` block on a constant |
| `stop?` | 🔴 未 | 0 / 1 | `p(x.stop?)` block on a constant |
| `terminate` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `thread_variable?` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `thread_variable_get` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `thread_variable_set` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `thread_variables` | ⚪ Spinel で動かず | 0 / 0 | `p(x.thread_variables)` Spinel: コンパイルできない: spinel: 1 refusal, nothing written |
| `to_s` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |
| `value` | 🔴 未 | 0 / 1 | `p(x.value)` block on a constant |
| `wakeup` | ⚪ 数えられず | 0 / 0 | CRuby で動いて毎回同じ結果になる書き方を作れなかった |

</details>
