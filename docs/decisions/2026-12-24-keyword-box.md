# 呼び先が文面から決まらないキーワード引数などを読む（2026-12-24）

## 決めたこと

Spinel のテストのうち、引数の形だけが理由で読めないもの（486 本）を、`Eval.lean` を変えずに読む前の書き換えで減らす。意味論と定理の主張は変えない。
同じに動くと文面から言い切れないファイルは、そのまま残して断る。

| 元の形 | 書き換えた形 | 段 |
| --- | --- | --- |
| 同じ名前の def が違うキーワードを取る、`send` で呼ぶ、組み込みのメソッドと名前が重なるなどで、呼び先が決まらない `x.f(1, k: 2)` | `x.f(1, Keywords__sr_box.new({k: 2}))`。その名前の def は全部 `def f(*a)` にして、本体の先頭で引数に分ける | `KeywordBoxPass` |
| Data の `K.new(**h)`・`x.with(**h)` と、Symbol でないキー | Hash からメンバーを順に取り出す関数 `__sr_data_K(h)` | `DataSplatPass` |
| クラスとモジュールの関数の `&b` のうち、同じ名前のインスタンスメソッドがあるもの | Proc をふつうの引数で受け取る、別の名前の関数 `__sr_class_f` | `ClassBlockPass` |
| `C.f(&x)` の x が Proc か nil かわからないとき | `&` と同じ検査をする関数 `__sr_block_value(x)` を通した引数 | `ExplicitBlockPass` |
| `xs.pack(f, buffer: b)` | `harness/library_sources/pack.rb` の `__sr_pack_buffer` | `PackPass` |

### キーワードを1つの目印にまとめる

`KeywordPass` は、キーワードをふつうの引数に並べ直す。同じ名前の def がどれも同じキーワードを取り、呼ぶ側が全部見えていなければできない。
`KeywordBoxPass` は、呼ぶ側では並べ直さず、キーワードだとわかる目印のオブジェクトに入れて渡す。受け取った def が、自分の引数の形に合わせて分ける。

- キーワードを取らない def も、その名前なら書き換える。目印の中身は、空でなければ最後の引数の Hash になる
- 確かめる順は CRuby と同じ: `**nil`、引数の数、足りないキーワード、知らないキーワード、既定値の式（書いた順）。例外のメッセージも合わせる
- 受け手が組み込みの値かもしれない呼び出しは、受け手がファイルのクラスのものかを実行時に見て分ける。組み込みのほうに行ったら、キーワードを Hash で
  渡しても同じに動くとわかる名前でなければ、対象外で止める
- 書き換えたファイルだけ、`SuperPass`・`RestPass`・`SplatPass`・`BlockPass`・`ExplicitBlockPass` をもう一度使う。キーワードがなくなると読める形があるため。
  すべてのファイルで2回使うと、前から読めていたテスト 40 本の読み方まで変わったので、この段の中に閉じた

目印に元の Hash をそのまま渡して「最後の引数が Hash ならキーワード」と読む案は、`f({k: 1})` と `f(k: 1)` を区別できないので採らなかった。

### クラスの関数の `&b`

`ExplicitBlockPass` は、f という名前の def と呼び出しが全部書き換えられるときだけ働く。`def self.run(&b)` と `def run` があると、`x.run` がどちらに届くか
決まらず、あきらめていた。`ClassBlockPass` はクラスの関数だけを別の名前にし、受け手がクラスだとわかる呼び出し（`C.f`・`self.class.f`・クラスの関数の中の `f`）
だけをその名前にする。元の名前には、呼ばれたら対象外で止まる関数を残す。書き換えなかった呼び出しがそこに届いても、違う結果にはならない。

## 書き換えないもの

- 引数の並びを調べるもの（`parameters`・`arity` と `method(:f)`）、`ruby2_keywords`・`refine`・`eval`・`BasicObject` があるファイル
- `respond_to?`・`initialize_clone`・`to_json` のように、Ruby が中からキーワードつきで呼ぶ名前、attr_reader や Struct のメンバーと同じ名前、
  `define_method` で定義し直す名前、組み込みのメソッドの alias
- Data の initialize・new・with を定義し直すファイル、Data のクラスを継承するファイル
- `instance_exec(k: 1) { |k:| … }`、`format("%<a>s", **h)`、`shuffle(random: r)`・`Time.at(t, in: z)` のような組み込みのメソッドのキーワード引数

## 効果

#535・#536・#537 を合わせた木と比べて、読めなかった Spinel のテスト 198 本が読めるようになり、143 本が CRuby と一致し、45 本は途中で対象外になり
（そこまでの出力は同じ）、10 本は意味論が使えない名前（`to_int` など）を持つので断る。読めなくなったものと、前と一致しなくなったものはない。

引数の形だけが理由で読めないテストの残りは、`instance_exec` のキーワード（5本）、名前つきの `format`（5本）のように、どれも数本ずつの別々の形。

## 確かめ方

- `harness/keyword_box_check.rb`（`make check` の `keyword-box-check`、300 本）: 引数の形が違う同じ名前のメソッドと、いろいろな渡し方の呼び出し、Data の
  `**h`、クラスの関数の `&b` を組み合わせたプログラムを作り、CRuby と意味論の出力（引数を評価した順と例外のメッセージを含む）を比べる。
  作る途中で、種を変えて 3,200 本を流して不一致 0
- `harness/pack_check.rb` に `buffer:` を足した。種を変えて 1,500 本で不一致 0
- `harness/source_rewrite_check.rb` で、読み方が変わった 277 本の書き換えの前後を CRuby で比べ、比べられる 247 本が全部同じ
- `tests/programs/` の `keyword_box.rb`・`data_splat.rb`・`class_function_blocks.rb`・`pack_buffer.rb`・`parcel_fee.rb` で、CRuby・Spinel・意味論の一致を
  確かめた。`pack_buffer_spinel_bugs.rb` は Spinel のバグ（pack が例外になると、buffer に書いたところまでを捨てる）

試したプログラムで同じに動くことまでで、書き換えの正しさの証明ではない。

### CRuby 4.0.4 の誤り

ランダム検査で、CRuby のほうの誤りが1つ見つかった。必須の引数とキーワードだけの def を、引数の合計の数が同じ別の場所から呼ぶと、後の場所で引数の数を調べず、
キーワードの値を取り違える。

```ruby
class C; def go(k: 1, m: 2) = [k, m]; end
C.new.go(k: 1, m: 4)
p C.new.go(0, k: 1)   # ArgumentError になるはずが [0, 2]
```

2行目がなければ ArgumentError になる。意味論はいつも ArgumentError にする。CRuby 固有の挙動として扱い、ランダム検査ではこの形を作らない。
