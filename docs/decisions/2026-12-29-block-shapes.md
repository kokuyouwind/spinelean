# 引数とブロックの残りの形を読む（2026-12-29）

引数（必須でない引数・`*r`・キーワード）とブロック（`&b`・`yield`）の残りの形で止まる Spinel のテストを、読む側だけで減らす。
`Eval.lean` と定理の主張は変えない。

## 決めたこと

| 形 | 読み方 | ファイル（`harness/`） |
| --- | --- | --- |
| 配列や Hash に入れた Proc の `\|a, b = 1, *r\|` | 値を1つの配列で受け取る Proc（`\|*__sr_many\|`）にし、本体の先頭で分ける。呼ぶところは変えない | `source_rewrite_many_procs.rb` |
| each が引数をとるか、渡す値の数が決まらない Enumerable のクラス | 使っている Enumerable のメソッドを、そのクラスの def として書く | `source_rewrite_enum_methods.rb` |
| だれもブロックを渡さない `&b` と `...` | `b = nil` と、`*r`（キーワードを渡すところがあれば `**k` も） | `source_rewrite_unblocked.rb` |
| `raise(cause: c)`・`raise(**h)`・`raise(*a, &b)` | CRuby と同じ例外。中身で決まるものは、動かしながら分ける | `source_rewrite_raise_forms.rb` |
| `f.call(x) { … break … }` | `catch`・`throw` | `source_rewrite_call_breaks.rb` |
| `proc { \|_a, _a\| … }.parameters`・`def f(s, a = (s =~ /x/), b = $~)` | 書いた並びの配列。既定の値は本体の先頭に移す | `source_rewrite_parameter_shapes.rb` |
| `xs.map!.with_index { … }`・`x.tap(1) { … }`・`&proc { … }.itself`・`f(a:)` | 同じに動く小さな形 | `source_rewrite_block_call_forms.rb` |
| 定数に対する `class_eval { … }` の値 | メソッドや定数を作らないブロックなら `instance_eval { … }` | `source_rewrite_eval_bodies.rb` |
| `next 1, k: 2`・`return *a, **k`・`pack(f, **h)` | 配列の値。`pack` は `buffer:` のほかの名前を ArgumentError にする | `source_rewrite_plain_forms.rb`・`source_rewrite_pack.rb` |

Spinel のテストで、対象外か読めないから一致になったものは 50 本（08abfde6 と比べた数。違う値になったものは 0 本）。

## 配列で受け取る Proc

これまでの `PackedProcPass` は、ファイルの中の Proc と呼び出しを全部「配列を1つ渡す」形にそろえる。呼ぶところが1つでもわからないと、
ファイル全体をあきらめていた。意味論は、書き換えが作った `|*__sr_many|` だけの Proc を持つので、Proc の側だけを直せば、どこから
呼ばれてもよい。組み込みのメソッドに直接書いたブロックと、`yield` で呼ぶブロックには使えない。そこは今までどおり止まる。

キーワードと一緒に渡す呼び出しがあるファイルでは使わない。CRuby の proc は、`**h` を書いた呼び出しでは h が空でも配列を分けず、
lambda は、`*xs` とキーワードを一緒に渡されて数が合わないとき、キーワードを数えない数を例外の文に書く。配列で受け取ると、どちらも見分けられない。

`arity` は `-1` に変わる。`arity` を尋ねるファイルでは、もともと `-1` の Proc だけを直す。

## Enumerable のメソッドを書く

CRuby の Enumerable には、each が渡した値の並びをそのままブロックに渡すもの（`map`・`count`・`any?` など）と、2つ以上なら配列に
まとめるもの（`select`・`find`・`group_by` など）がある。each が値を0個渡したときも、ブロックに0個で渡すものと `nil` を渡すもの
（`sum`・`each_with_index`）に分かれる。どれも CRuby 4.0.4 で測って表にした。

次のファイルでは使わない。

- each が yield の値を使う（CRuby は、呼んだメソッドごとに違う値を返す）
- `map(&:sym)` や `&f` で、ブロックでない値を渡す
- `respond_to?`・`send`・`lazy`・`Set` などから、足した def が見えうる

### 考えたほかの案

- `Eval.lean` の Enumerable に「渡した値の並び」を持たせる: `EnumerableSource` の補題とその使い手に広がり、全体のビルドも要る。
  並行する PR が `Eval.lean` を変えているので、今回は見送る
- each を、いつも配列を1つ渡す形に直す: `|x|` と `|x, y|` のどちらで受けるかで値が変わり、`count` などの数え方も合わなくなる

## 見つけて直した、前からの誤り

| 形 | 前の誤り | 直した後 |
| --- | --- | --- |
| 値を1つずつ渡すのではない each を持つクラスの `map(&:class)` | 値を返した（CRuby は、2つ目からを引数として渡すので ArgumentError） | 読まない |
| `h.select!.each { \|*x\| … }`（h は Hash） | 値を1つ渡されるものと読んだ（CRuby はキーと値の2つ） | 2つ渡す。`each` の受け手がわからなければ読まない |
| `NilClass#nil?` を定義し直したファイルの `block_given?` | ブロックがなくても真になった | 自作の `nil?` を呼ばずに調べる |
| `def g(...) = h(...)` に渡したブロックを、h が `yield(*xs, **opts)` で呼ぶ | 必須でない引数を持つブロックが、呼ばれないものと数えられた（別の理由で止まり、値は出ていなかった） | ブロックが先へ渡ると数える |
| `q.call(...)`・`q.call(*r, **k)` で、キーワードが空で値が配列1つ | 必須でない引数を持つ Proc に、配列を分けて渡した（CRuby は分けない） | 分けて渡さない。受け手が決まらなければ対象外で止める |
| 変数に入れたか、ほかの書き換えと一緒になった `("a".."c").each_slice(2**60)` | 値を返した（CRuby は ArgumentError） | 2**20 以上は対象外で止める |
| 値を2つ渡す each を持つクラスの定義より前の `xs.select(&->(x, y = 9) { … })` | まだないクラスを読んで NameError になった | クラスがあるときだけ調べる |
| トップレベルに `def proc` があるファイルの `f.yield(x)` | 例外の文が `call` になった | 読まない |

## 確かめ方

- `harness/block_shape_check.rb`（`make check` の `block-shape-check`）: 上の形を乱数で組み合わせ、CRuby と意味論を比べる。10本に1本は、
  書き換えが足す文の呼ぶメソッド（`nil?`・`<<`・`is_a?` など）を定義し直したファイルにする
- `tests/programs/block_shapes_*.rb`（9本）。`block_shapes_return.rb` は、`return *list, **options` で Spinel が配列を入れ子にする誤りの回帰用
- `tests/programs/parcel_postage.rb`: `raise(limit: 1000)` に来る引数（TypeError）と来ない引数（値）の、両方の仕様の例

## 残り

どれも、対象外で止まるか読まない。違う値にはならない。

- `Class.new { … }`・`Struct.new { … }` を返すメソッドや、名前を実行時に決めるクラスのブロック
- method_missing で別のオブジェクトに渡すクラスのブロック
- 値の数が決まらない Enumerable の `lazy`・`to_set`・`each_slice` など
- `raise(e, "message")` の e が例外のオブジェクトのとき
