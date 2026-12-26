# 引数の形の残りを読む（2026-12-27）

Spinel のテストのうち、メソッドとブロックの引数の形だけが理由で読めないものは、数え直すと 183 本あった。本数の多い形から、
読む前の書き換えで読む。`Eval.lean` と定理の主張は変えない。

## 新しく読む形

| 元の形 | 扱い | 段 |
| --- | --- | --- |
| キーワードを取らない def・`initialize` を呼ぶかもしれない `f(**h)`・`K.new(**h)`・`send(:f, **h)` | キーワードを目印のオブジェクトで渡し、受け取った側で、空なら捨て、空でなければ Hash を最後の引数にする | `KeywordBoxPass` |
| `rescue`・`begin`・ブロック・`@x = …`・`yield`・`raise` のある既定値 | `*args` で受けて、本体のはじめに左から順に入れる | `KeywordBoxPass` |
| キーワードを取る def と、Proc・yield・`method(:f)` の両方があるファイル | 前はファイルごと断っていた。断るのは、キーワードを Proc の呼び出しへ渡し、メソッドも値にしているときだけにする | `KeywordBoxPass` |
| 受け手がわからない `xs.map { \|*r\| … }`・`{ \|a, b = 1\| … }` と、Enumerator のあるファイル | 配列か Hash として読み、受け手が Enumerator か自作の Enumerable なら、動かすときに対象外で止める | `ProcPass` |
| `*x` とほかの引数を混ぜて呼ぶ lambda | 数が合うときの動きは文面から決まる。合わないときの「given」の数は CRuby の書き方で変わるので、対象外で止める | `ProcPass`・`PackedProcPass` |
| メンバーの順でない `K.new(b: 1, a: 2)`（`K` は Data） | 書いた順に計算して Hash に入れ、メンバーの順に渡す | `DataSplatPass` |
| `proc { … }.ruby2_keywords`（`*r` のないもの） | `proc { … }` | `PlainFormPass` |

## 見つけて直した誤り

どれも前からある誤りで、検査で見つかった。

- `f(a: x, b: y, a: z)`: 同じキーが2つある呼び出しでは、CRuby は先に書いた組の値を計算して捨てる。`**o` で受けると並びは `b`、`a` になる。
  前は `a`、`b` の順で渡していた。`f(b: (x; y), a: z)` に直す。`**h` も混ざるときは、CRuby も `a`、`b` の順になる
- `f(*a, a.pop, k: 1)`: `*a` が1つでキーワードがあると、CRuby は `a.pop` の後で `a` の中身を読む。`k: 1` を `**{k: 1}` に変えると先に読む。
  書き方で変わり、言語の決まりとは言えないので、後ろの引数が配列を書き換えうる呼び出しは、動かすときに対象外で止める
- `class Opts < Struct` のメソッドの中の `a`: `S = Opts.new(:a)` のメンバーを呼ぶのに、どこにもない名前とみなして NameError にしていた
  （`BareCallPass`）。同じ名前の `a` を持つ別のクラスがあるファイルで起きる。`Struct`・`Data` を継承したクラスの中の名前は、あるとみなす

## CRuby 4.0.4 の誤り

`k(b: 1, a: 2, b: 3)` のような同じキーが2つある呼び出しの後で、引数の数の合わない `k(13, a: 14)`（`def k(a:, b: 0)`）を呼ぶと、
CRuby 4.0.4 は例外を出さずに `[13, 0]` を返すことがある。ほかの def の数を変えると起きなくなるので、言語の動きではなく CRuby の誤りとみなす。
書き換えた後の文面は、Spinel のテストの期待する出力と同じ ArgumentError になる。`harness/source_rewrite_check.rb` は、この1行だけを直してから比べる。

## 読まないままの形

残りは1〜8本ずつなので見送った。

- `Struct.new(…, keyword_init: true)` を、変数に入れたクラスとして使う形（約8本）
- `respond_to?(m, true)` と `method_missing` のあるクラスへのキーワード（6本）、`def each(&b)`・`def each(...)` の自作の Enumerable（6本）
- 値を2つ渡す Enumerator の `{ |*r| … }`（約5本）、`curry`・`to_proc`・`>>` で作った Proc（4〜5本）、`_` が2つある引数（4本）
- `String.new`・`Hash.new` の引数の数が合わない形（4本）、例外の `new` のキーワード（4本）、`x, *y = obj`（3本）
- 組み込みのメソッドの残り: `pack(buffer:)`・`each_line(chomp:)`・`unpack(offset:)`・`Time.at(**h)`・`warn(uplevel:)`

`Eval.lean` を変えないと読めないと決まった形はない。

## 効果

読めない 6216 本のうち、main と比べて 32 本が読めるようになって CRuby と一致し、対象外で止まっていた 5 本も一致した。ほかに 18 本は、読めるが途中で
対象外で止まる（そこまでの出力は同じ）。違う値になったもの、一致しなくなったものはない。

## 確かめ方

- `harness/argument_form_check.rb`（`make check` の `argument-form-check`）: 上の形を混ぜたランダムな差分テスト
- `make changed-programs`: 読み方の変わったプログラムを全部、CRuby と意味論で比べる。`f(*a, a.pop, k: 1)` の誤りはこれで見つかった
- `tests/programs/argument_forms.rb`・`struct_subclass_members.rb`・`parcel_quote.rb` と、その仕様 `lean/SpinelSem/Specs/ParcelQuote.lean`
