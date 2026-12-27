# 実行時に決まる名前とクラスの呼び出しを読む（2026-12-27）

Spinel のテストのうち 127 本は、名前やクラスを実行時に決める呼び出し（`x.is_a?(k)`・`k.method_defined?(n)`・`instance_variable_get(n)` など）だけが
理由で、ファイル全体が読めなかった。形ごとに分け、読む前の書き換えで読めるものを足す。`Eval.lean` と定理の主張は変えない。

## 新しく読む形

| 元の形 | 扱い | 段 |
| --- | --- | --- |
| `x.is_a?(k)`・`x.kind_of?(k)`・`x.instance_of?(k)`（k は変数や式）、`x.is_a?(Class)`・`x.is_a?(Module)` | `k === x` か `x.class == k` で答える関数。k がクラスでなければ TypeError | `KindPass` |
| クラス自身の `def self.name`・`self.to_s`・`self.inspect` と、そのクラスの値の表示 | 定義を改名し、`puts`・`p`・式展開・`join`・`&:to_s` などが中で呼ぶ分を、関数の呼び出しに書き出す | `ClassTextPass` |
| `k.method_defined?(n)`・`k.instance_methods(false)` など（k は変数） | ファイルのクラスごとに答えを並べた関数。ほかのクラスは対象外で止める | `ListPass`（`ListValues`） |
| 名前の決まらない `x.instance_variable_get(n)`・`instance_variable_defined?(n)`、いろいろな受け手への `instance_variables` | 変数の名前ごとの枝。組み込みの値は変数を持たない | `ReflectionPass`・`IvarListPass` |
| クラスの関数の中の `defined?(@x)`、`defined?(super)`、`defined?(o.a.b)` など | 文面から決めるか、代入が動いたことをグローバル変数に覚える | `DefinedPass` |
| `a.object_id == b.object_id`、`id = a.object_id` を後で比べる形 | `a.equal?(b)` | `ObjectIdPass` |
| `self.class.const_get(n)` | 継承されないクラスの中なら、そのクラスの `const_get` | `ConstantLookupPass` |
| 文面に見える Proc の `source_location` | `[__FILE__, 行]` | `LiteralValuePass` |

## 決めたこと

- 足した関数は、クラスを定義する前にも呼ばれうる。その場合は定数を読まず、`k.to_s` の名前で比べる
- 並べた一覧（`instance_methods(false)`）の順は、決められないときに順を使うなら対象外で止める
- クラスの表は、問いが動きうる間に変わらないときだけ使う。`END`・`lazy`・外へ返る lambda の中の問いは、後で動くものとして扱う
- 名前を値として持ち回るファイル（`m = :to_s; xs.map(&m)`、`method(:puts)`）・`self.==` を定義したファイル・組み込みの操作が投げうる例外の文面を読むファイルでは、クラスの `to_s` などを書き出さない
- `id = a.object_id` の変数に a を入れるのは、比べる前に代入が必ず動いているときだけ。動いていなければ変数は nil で、nil の番号とも違う
- 値を入れた順を控えたオブジェクトが凍結されていて、書き込みが FrozenError になるときは、対象外で止める（文面に控えの変数が出る）
- `defined?` で、組み込みのクラスがメソッドを持つかは、CRuby を起動しただけで持つものだけを見る。harness が読み込んだ json などのメソッドは数えない

## 途中で見つけて直した誤り

書き換えの中身を知らない別の目で、珍しい書き方のプログラムを2回に分けて約 1,800 本書いて比べた。違う値になる形が 44 種類見つかり、どれも直すか、
読まないようにした。`make changed-programs` でも、Spinel のテストの書き換えの前後が違うもの 14 本を見つけて直した。

main に前からある誤り（この PR で直した）:

- `attr_reader :a` だけがあり、計算した名前で値を入れると、`instance_variables` に `:@a` が出なかった。`attr_accessor(*%i[a b])` も同じ
- `{ 5 => 2 }.select(&:object_id)` のように値を2つ渡すブロックで、ArgumentError にならなかった
- `object_id` を並べ替えると ArgumentError になっていた。いまは対象外で止める
- `defined?` が、ブロックつきの受け手のブロックを動かさなかった。`Comparable`・`Enumerable` のメソッド、`self.a = 1`、`self == 1`、`class << self` の
  `alias` で作ったメソッドを「ない」と答えていた。定義のない引数より前にある呼び出しを動かさなかった
- `END { … }` と `lazy.map { … }` の中のメソッドの一覧と、クラスの本体の途中で呼ぶ関数の中の `respond_to?` が、違う時点の答えになっていた
- 表を作れない下のクラスの値の `respond_to?` を、上のクラスの表で答えていた
- 書き込める順を控えたファイルの、凍結したオブジェクトの FrozenError の文面に、足した変数が出ていた
- `is_a?` を定義し直したか取り消したファイルの `x.is_a?(MatchData)` を、`MatchData === x` にしていた（自分の `is_a?` を呼ばない）
- `h.default_proc = proc { |t, k| t[k] = 1 }` の後の `p h, h["x"]` で、`"x"` が入る前の `h` を表示していた（`ShownFormPass` が `Hash.new` のブロックしか見ていなかった）
- 名前を変えたクラスのあるファイルの `p a, b` で、`b` が `a` の値を変えると、変わる前の `a` を表示していた（`p h, h.dig(1)`、`p xs, f[]`、`alias` で作った
  メソッドなど）。`ShownFormPass` が、値を変えるメソッドを名前で並べていたため。値を変えないと言える呼び出しだけを並べる形に改めた
- 同じファイルの `puts [M::C].to_s`・`k.name`・`xs.join`・`xs.map(&:to_s)`・`$stdout.puts M::C` に、書き換えた後の名前（`M__sr_C`）が出ていた
- `class D < Object.const_get(:C)` で継がれるクラス C の中の `const_get(:K)` を、いつも C の定数で答えていた
- 取り消した `C.f` を呼んだときの NoMethodError で、出力をする自分の `C.name` を、message を読む前に呼んでいた（その形は書き換えない）
- `:p` という Symbol のあるファイルの `p x` に、書き換えた後の名前が出ていた。`Enumerator.new` のブロックに渡る値の `y.class` も同じ
- 上のクラスから継いだ公開のメソッドを、開き直した本体の `private` より前に呼ぶと、NoMethodError にしていた（その形は書き換えない）
- インスタンス変数を足した組み込みのクラスを開くより前の `x.dup` が、NoMethodError になっていた

足している途中の段の誤り（main には入っていない）は、クラスを定義する前に動く関数が NameError になる、複数行の `#{ }` に括弧が混ざる、
上のクラスや `attr_writer` が入れたクラスの変数を `defined?(@x)` が見落とす、組み込みの操作が
投げる例外の文面が自作の `to_s` を使わない、など。

レビューで見つけた誤り: `__method__` を使う `self.name` の改名、`undef is_a?`、自分の `frozen?`・`method_missing` を持つクラス、`[C].join(1)` の例外の順、
`map` の中の `return`・`break`、文字列の名前で送る `extend`、`BEGIN` の中の問い、def の中と外の同じ名前の変数。どれもランダム検査に形を足した（`BEGIN` と `extend` は意味論が読まないので除く）。
2回目のレビューで見つけた誤り: 改名した `self.name` への `private_class_method`・`undef`、クラスの名前に別の値を入れ直す定数、自分の `inspect` を持つ Array・Hash の下のクラス、
`class M < Module` のオブジェクト、自分の `respond_to?`、`define_singleton_method(:object_id)`、`BEGIN` の中の `source_location`、文字列の名前で取り出したメソッド、
`alias :"f#{n}" f`、組み込みの値に入れたインスタンス変数（`s.instance_eval { @x = 1 }`）、括弧のない `Class.new C`。どれも、そのファイルではその書き換えをしないか、対象外で止める。
名前を変えたクラスのあるファイルで、`self.name` などが文字列でない値を返すクラスも読まない（名前を戻す `.gsub` が動かない）。
`alias`・`BEGIN`・`Class.new C` のほかは、ランダム検査に形を足した。
ランダム検査の土台（`rewrite_output.rb`）は、捕まえなかった例外のクラスも比べるようにした。

## 効果

`make changed-programs` で main と比べて、足したテスト6本を除き、読めない→一致 72 本、読めない→対象外 23 本、対象外→一致 3 本。違う値になったもの、
一致しなくなったものはない。この題材だけが理由で読めなかった 127 本のうち、59 本が一致し、20 本が対象外になった（48 本は読めないまま）。

## まだ読めない形

`Eval.lean` を変えないと答えられないもの（いまは対象外で止まる）: 同じかどうかのわからない String の `frozen?`（5本）、組み込みの値への
`instance_variable_set`（4本）、`instance_variables` の順（2本）、Range や String の `equal?`（2本）、`Class#include?`・`Class#size`・
`NoMethodError#name`・nil の `__send__`・Object の `inspect`・`Enumerable#grep`（1本ずつ）。

読む側で残るもの: メソッドの値（`method(n)`・`instance_method(n)`、約20本）、`ObjectSpace.define_finalizer`（2本）、`method_added`、`ruby2_keywords`、
`public_methods(false)`、受け手のない `public_send(:initialize)`、extend したモジュールの `const_get`（1本ずつ）。

## 確かめ方

- `harness/reflection_call_check.rb`（`make check` の `reflection-call-check`）: `kinds`・`ivars`・`defineds`・`texts`・`lists`・`ids` の6つの題材のランダムな差分テスト
- `make changed-programs`: 読み方の変わったプログラムを全部、CRuby と意味論で比べる
- `tests/programs/class_kind_values.rb`・`class_own_texts.rb`・`class_method_questions.rb`・`class_memo_defined.rb`・`object_id_comparisons.rb`・
  `computed_ivar_names.rb`
