# 組み込みのクラスの読めないメソッドと、処理系の名前を読む（2026-12-27）

Spinel のテストのうち 157 本は、組み込みのクラスのメソッドか定数を1つ読めないだけで、ファイル全体が読めなかった。形ごとに分けると、
`RUBY_ENGINE` などの処理系を知らせる定数、`C.ancestors` などクラスの木を聞くもの、include にも使うモジュールの値、クラスの別名、
組み込みのクラスとモジュールの関数に分かれる。どれも読む前の書き換えで読む。`Eval.lean` と定理の主張は変えない。

## 新しく読む形

| 元の形 | 扱い | 段 |
| --- | --- | --- |
| `Array[*xs]`・`Integer.sqrt(x)`・`Complex.rect`・`Complex.polar`・`Regexp.linear_time?`・`Encoding.find`・`Warning[:deprecated]`・`Array.try_convert(x)`・`Integer.allocate` など | 同じ値と例外になる関数か式（`harness/library_sources/core_calls.rb`） | `CoreCallPass` |
| `Kernel.puts x`・`::Kernel.format(…)` | 受け手のない呼び出し。自作のクラスに同じ名前のメソッドがあれば、main で作った lambda を通す | `KernelCallPass` |
| `RUBY_ENGINE`・`RUBY_VERSION` など9つの定数 | 外から渡す文字列の列（下の節） | `RubyConstantPass` |
| `C.ancestors`・`C.subclasses`・`C.included_modules`・`C.superclass`・`C.include?(M)` | 文面から決まる答え。受け手が変数なら、クラスごとの場合分けの関数 | `ClassTreePass` |
| include・extend・prepend にも使うモジュールの値（`traits = [M, N]`・`m === x`・`xs.grep(m)`） | M という名前のクラスの値 `M__sr_v` | `ModuleValuePass` |
| `A = Foo; class A`・`A = 1.class; class A` | `class Foo`・`class Integer` | `ClassNamePass` |
| `Row.send(:build, 1)` | `Row.build(1)` | `ClassNamePass` |

## 処理系の名前は、外から渡す

`RUBY_ENGINE` の値は CRuby と Spinel で違い、版もビルドごとに変わる。1つの値に決めて読むと、ほかの処理系で動かしたときに定理が当てはまらない。
乱数や時計（[2026-12-25-current-time-input.md](2026-12-25-current-time-input.md)）と同じく、`ProgramInput` に文字列の列 `ruby` を足し、定理の側では任意の値として扱う。

- 並びは `RUBY_ENGINE`・`RUBY_VERSION`・`RUBY_PLATFORM`・`RUBY_DESCRIPTION`・`RUBY_ENGINE_VERSION`・`RUBY_PATCHLEVEL`・`RUBY_RELEASE_DATE`・
  `RUBY_COPYRIGHT`・`RUBY_REVISION`。使う定数の値が列になければ、対象外で止まる
- 差分テストと `bin/spinelean run` は、比べる相手に合わせて、CRuby モードには動かしている CRuby の値を、Spinel モードには固定したコミットの Spinel の値を渡す。
  Ruby のファイルの先頭に `# input: {"ruby": ["jruby", "3.4.0"]}` と書けば、その列を意味論にだけ渡す
- 何も渡さないときの定理の `program` は、`["ruby", "4.0.4"]` を渡したもの。動かす機械で変わる残りは入れない
- 値のエンコーディングは CRuby が US-ASCII、Spinel が UTF-8 なので、エンコーディングが見えるファイルは読まない

`tests/programs/worker_kind.rb` は処理系の名前で文字列を選ぶプログラムで、名前が何であっても出力が決まることを `Specs/WorkerKind.lean` の
`program_output_input` で証明した。

## クラスの木の調べ方

`ClassTreePass` は、ファイルの中のクラスとモジュールと同じ形のものを、読む側の CRuby の上に名前なしで作り、`ancestors` などを聞く。include・prepend の順や
重なりの決まりを書き写さずに済む。文を上から順にたどるので、`C.ancestors` の答えは、その行までに動いた include だけを反映する。

定義や include が条件やくり返しの中にあるファイル、`inherited`・`const_set`・`refine`・`append_features` などを使うファイル、
木を変えうるライブラリを `require` するファイルは読まない。

## 途中で見つけて直した誤り

- `(?<n>x)(?=(a))` は、名前のある括弧があると名前のない括弧が値を取らないので、`Regexp.linear_time?` は true になる。false と答えていた
- `Rational.allocate`・`Complex.allocate` は TypeError でなく NoMethodError になる
- 自作のクラスの中の `Kernel.format(…)` をトップレベルの関数に通しても、self は変わらず、自作の `format` を呼んでしまう。main で作った lambda に変えた
- 組み込みのものが変わるファイルでは書き換えられない: `def Kernel.format`、`Thread` を開き直した中の `Kernel.raise`、`Encoding.default_internal, x = …`、
  Warning を値にした `w[:deprecated] = true`、`warn(…, category:)`、Enumerable を extend したクラスの `include?`
- 自分を別のプロセスで動かすファイルの `RUBY_ENGINE` は、子のプロセスの値がわからないので読まない

## 効果

`make changed-programs` で main と比べて、読めない→一致 81 本、対象外→一致 2 本、読めない→対象外 15 本。違う値になったもの、一致しなくなったものはない。
この題材だけが理由で読めなかった 147 本のうち 63 本が一致した。残りは下の形で止まる。`bootstraptest` と手元のテストプログラム集も数に含む。

## まだ読めない形

ARGF、`Gem`、`Encoding.list`、`DATA`、`const_set`、トップレベルの `include`、`o.extend(M)`、条件の中の定義（`if RUBY_ENGINE == …; def …`）、
自作の `to_ary` などを持つオブジェクトの `try_convert`。1〜4 本ずつに分かれる。

## 確かめ方

- `harness/core_call_check.rb`（`make check` の `core-call-check`）: 上の形を混ぜたランダムな差分テスト
- `make changed-programs`: 読み方の変わったプログラムを全部、CRuby と意味論で比べる
- `tests/programs/core_calls.rb`・`class_trees.rb`・`mixed_module_values.rb`・`class_alias_sends.rb`・`ruby_constants.rb`・`worker_kind.rb`
- `tests/programs/spinel_bug_array_brackets_splats.rb`・`spinel_bug_integer_sqrt_string.rb`・`spinel_bug_ruby_engine_in_module.rb`: Spinel が CRuby と違う形
