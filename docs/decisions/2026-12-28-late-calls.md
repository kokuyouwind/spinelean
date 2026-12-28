# 読めない呼び出しが1つあっても、そこへ来るまでは動かす（2026-12-28）

組み込みの残りのメソッド（`setpgrp`・`sample`・`backtrace_locations` など）を1か所で呼んでいるだけで、ファイル全体を読めないと答えていた。
Spinel のテストのうち、理由がこれだけのものが 125 本ある。読む側だけを直し、`Eval.lean` と定理の主張は変えない。

## 決めたこと

ふだんの読み方を全部試しても読めず、理由に呼び出しが入っているときだけ、もう一度読む。このときは、読めない呼び出しを次のどちらかにする
（`harness/ast.rb` の `late_read`・`late_stop`）。

| 呼び出し | 読み方 |
| --- | --- |
| 名前を知らないメソッドを、受け手をつけて呼ぶ | そのまま呼ぶ。意味論が、受け手の値を見て NoMethodError にするか、対象外で止まる |
| ほかの読めない呼び出し | `%oom:理由` という名前の呼び出しにする。そこへ来たら対象外で止まる |

来なければ、答えはふつうに出る。来ても、それまでの出力は CRuby と同じところまでになる。引数を動かす前に止まるので、引数の中の出力は
出ないことがある。

ふだんの読み方で読めるファイルの読み方は変わらない。定理を出したファイルの AST も変わらない（下の 5 本は、別の直しによるもの）。

`bin/spinelean check` は、止まりうる呼び出しを1行ずつ警告にする。`tests/programs/alarm_level.rb` は、読めない `system("beep")` のある
メソッドについて、そこへ来ない引数での仕様を証明した例。

### 後に延ばさないもの

`exec`・`exit!`・`fork` は、呼び出しより前の動きを変える。`exec` と `exit!` は、CRuby がまだ書き出していない出力を捨てる。
これらが読めないときは、前と同じくファイル全体を読まない。

### 考えたほかの案

- 読めない名前を1つずつ `Eval.lean` に足す: 125 本の名前は 80 種類を超え、1つで 1〜3 本しか増えない。全体のビルドも要る
- 読めない文だけを捨てて残りを読む: 捨てた文が後の値を変えるので、違う値になりうる

## 合わせて読めるようにした書き方

`harness/source_rewrite_self_calls.rb`（`SelfCallPass`）と、前からある書き換えに足した。

| 形 | 読み方 |
| --- | --- |
| `__method__`・`__callee__` | メソッドの名前の Symbol。メソッドの外では `nil` |
| `fail "x"` | `raise "x"`（自作の `fail`・`raise` があれば書き換えない） |
| `pp x` | 1行に収まる組み込みの値なら `p x`。収まらなければ対象外で止まる |
| 受け手を省いた `then`・`tap`・`instance_variables` など | `self.` をつける |
| `H = Hash; H.new` | `Hash.new` |
| 値に入れたクラスの `k.allocate` | クラスごとに分ける。`Integer` などは TypeError |
| `e.reason`・`e.exit_value`（LocalJumpError） | 抜けたときの理由と値を覚えておいて返す |
| `$LOADED_FEATURES` に最初から入っている `require "set.rb"` など | 何もしない |

## 見つけて直した、前からの誤り

| 形 | 前の誤り | 直した後 |
| --- | --- | --- |
| いつも真を返す `==` のあるクラスの `clone`・`dup` など | 自分自身を返すことがあった（`x == true` と比べていた） | `true == x` と比べる |
| `raise(*[TypeError, "s"])`（`cause` を見るファイル） | 2つ目の値を `cause` と取り違えた | 読まない |
| 受け手をつけて呼ぶ private の `hash`・`freeze`・`frozen?` | 値を返した | 読まない |
| 2度書いた引数 `\|_a, _a\| _a` | 後の値になった（Ruby は1つ目） | 名前を分ける。分けられなければ読まない |
| クラスの本体で、`V = 2` より前に動くブロックや lambda の中の、外側の `V` | NameError になった | 読まない |
| `UncaughtThrowError.new` | ふつうの例外と同じに作った（Ruby は引数が2つ以上要る） | 読まない |

`==` の向きを変えたので、定理のある 5 本（`bankers_round`・`draft_version`・`parcel_labels`・`regexp_forms`・`shelf_slots`）の生成物が変わった。
証明は書き換えずに通る。

## 効果

main（8020d011 で数え直した表）と比べた。

| main → この変更 | 本数 |
| --- | --- |
| 読めない → 一致 | 125（理由が組み込みのメソッドだけだった 125 本からは 56、ほかの理由も並んでいたものから 69） |
| 読めない → 対象外 | 約 1,640（そこへ来るまでの出力は同じ） |
| 読めない → 時間切れ | 7（GC を何度も起こすテスト） |
| 一致 → それ以外、違う値 | 0 |

bootstraptest は、一致していなかった 275 本を動かして、新しく一致するものも違う値もなかった。

`require_dead_branch_shebang_entry.rb` は、CRuby が1行目の `#!` のために LoadError にする、Spinel だけのテスト。
Spinel の期待する出力とは一致するので、`harness/known_differences.tsv` に入れた。

## 残り

対象外で止まる 61 本は、来てしまう呼び出しに中身が要る。どれも 1〜5 本ずつで、`sample`・`shuffle`、`backtrace`、
値を2つ渡す Enumerator への `&:sym`、`remove_instance_variable`、クラスの値の `method_missing` など。多くは `Eval.lean` の変更が要る。

## 検査

- 差分テストは、比べるプログラムにスタックの大きさの環境変数を渡さない（`harness/time_limit.rb` の `DEFAULT_STACK`）。深い AST を読むために
  広げた大きさが CRuby にも渡り、新しく読めた `stack_overflow_inside_allocation.rb` が 13 GB 使って、同時に動く検査が止められていた
- `harness/late_call_check.rb`（`make check` の `late-call-check`）: 組み込みのメソッドの名前と受け手の値を乱数で選び、意味論が止まるまでの
  出力が CRuby と同じかを見る。書き換えた形も混ぜる。いつも真を返す `==` の誤りは、この検査が見つけた
- 前は読めなかった Spinel のテスト 5,465 本を全部動かし、期待する出力と比べた。前から読めていた 11,527 本は、main と AST を比べた
