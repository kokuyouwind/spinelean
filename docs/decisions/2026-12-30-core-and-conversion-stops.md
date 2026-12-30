# 組み込みクラスの開き直し・継承と、変換・演算子の書き換えをやめる条件を狭める（2026-12-30）

書き換えの段があきらめる場所（`raise GiveUp`）を1か所ずつ効かなくして動かすと、Spinel のテストが一致まで届く場所がある。
そのうち、組み込みクラスの開き直しと継承（36本）と、変換・演算子・ないメソッド（17本）で止まる53本を見直した。
条件は外さず、正しいと言える形にだけ狭める。読む側だけを直し、`Eval.lean` と定理の主張は変えない。

## 決めたこと

組み込みクラスの開き直し:

| 形 | 読み方 |
| --- | --- |
| Integer・String に足した `==` の中の `super` | Comparable の `==` と同じ。`<=>` が nil なら false、0 なら true。`<=>` と `zero?` を定義し直していないときだけ |
| `m.-(1, 2)` のように、数の合わない引数で演算子を呼ぶ形 | 足したメソッドが受け取るなら呼ぶ。組み込みの演算子に届いたら対象外で止める |
| 組み込みの演算子を定義し直したファイルの `x += v`・`a[i] += v`・`o.f += v` | `x = x + (v)` に書き下す。受け手と添字は1度だけ計算する |
| `TABLE[k]` で取り出した名前の `send`、継承したクラスがあるファイルの `send(name)` | 名前が、足したメソッドか、別に扱う名前（`is_a?`・`dup` など）なら対象外で止める |
| `Integer.class_eval { 3 }`、`begin … ensure（値だけ） … end` で包んだ def | 値と、中の文を並べたものに直す |
| 組み込みクラスの本体の `include M`、`def self.=~(x)` | フックのないモジュールなら読む。演算子の名前のクラスの関数は、クラスを値にしないファイルで読む |
| 足したメソッドの中の `to_enum(:f)` | Enumerator を作れなければ、そこに来たときに対象外で止める |

組み込みクラスの継承:

| 形 | 読み方 |
| --- | --- |
| 継承したクラスの `to_a(*r)` | `r` が空なら写しを作り、空でなければ組み込みの例外 |
| `C.ancestors.include?(Numeric)`、`(Numeric).inspect` | C が Numeric を継承すると書いてあれば true。名前の表示だけの使用は、継承を変えない |
| `initialize` を持つ String の `String.new(*a)` | `a` の数を見てから作る。2つ以上は ArgumentError |

メソッドの一覧（`instance_methods`・`method_defined?` など）:

| 形 | 読み方 |
| --- | --- |
| 条件つきの def や、メソッドの中の `define_method` があるファイル | 変えうるクラスを求め、そのクラスに関わる問いだけを答えずに残す。変えうるクラスがわからなければ、今までどおり何も書き換えない（`source_rewrite_list_changes.rb`） |

変換と演算子:

| 形 | 読み方 |
| --- | --- |
| `to_str` と自作の `==` を持つ値を、文字列と比べる形 | `"a" == x` は `x == "a"` に聞く。`===` は聞かない |
| `def to_proc(*)` と、`raise` だけをする to_proc | 引数のない to_proc と同じに読む。`f(*a, &x)` で to_proc が要り、`a` を書き換えうるなら対象外で止める |
| 数の演算子を定義し直したファイルの `7 % 2`・`a[0]`・`C.new.step` | 受け手と引数が整数、添字が1つ、受け手が自作のクラスの新しい値なら、組み込みは定義し直した演算子を呼ばない |
| 値を捨てる `K.new` でしか使わないクラスの `coerce` | だれも呼べないので、def を消す |

効果（main と比べた数、足したテストを除く）: Spinel のテストの一致 +29 本（見直した 53 本のうち 28 本と、ほかに 1 本）、読めない → 対象外 9 本、
対象外 → 読めない 1 本（`io_buffer_method_defined.rb`）、違う値と一致からの後退 0 本。
表（docs/coverage/spinel.md）は後でまとめて数え直す。

## main に前からあった誤り

ランダム検査で、main にも前からある違う値が5つ見つかったので、一緒に直した。

- `to_str` と自作の `==` を持つ値 `k` について、`"a" == k` と `["b"].include?(k)` が `k` の `==` に聞いていなかった
- `to_str` などを持ち、Comparable を include したクラスの `k == k` が、`<=>` が 0 を返さないと false になっていた。CRuby は先に同じものかを見る
- `f(*$list, &v)` で、`v.to_proc` が `$list` を書き換えると、CRuby は書き換えた後の中身を渡す。意味論は前の中身を渡していた。この形は対象外で止める
- 自作の `initialize` を持つ例外を値で `raise e, m` すると、後で書く例外クラスの名前をまだないうちに読んで NameError になっていた
- 自作の `call` があるファイルで、`:f.to_proc.call(x, k: 1)` のキーワードが、値の Hash として f に渡っていた。この形は対象外で止める

## 残り（どれも読まないか、対象外で止まる）

- 演算子を定義した継承クラスの `x[k] op= v`、prepend を後から足して変える演算子
- `send(*args)` を転送する method_missing、method_missing の中の `super` と Comparable の組
- `Object` への条件つきの def があるファイルの一覧、後から開く `Enumerable`
- 例外のクラスと `class Module` の `def self.name`・`name`
- `to_ary` を足した String、`to_str` を足した Symbol、BasicObject を継承したクラスの残り
- 値にしたクラスが include するモジュールの `@x`、フックの中で define してから prepend する形
- `to_str` を持つ値の `equal?`・`object_id`、文字列の `when` と `to_str`・`==` の組

## 検査

- `harness/core_stop_check.rb`（`make check` の `core-stop-check`）: 狭めた条件の境目の両側を作る 18 種類のランダムなプログラムを、CRuby と意味論で比べる
- `tests/programs/` の `core_stop_*.rb` 17 本・`raise_before_class.rb`・`symbol_proc_beside_call.rb` と、Spinel が CRuby と違う `spinel_bug_include_to_str.rb`・`spinel_bug_string_new_splat_count.rb`
- `make changed-programs` と、種を変えた `harness/rewrite_mix_check.rb`
