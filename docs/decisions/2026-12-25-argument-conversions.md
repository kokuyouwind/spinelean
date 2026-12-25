# 組み込みのメソッドに渡した引数の to_int・to_str・to_hash を呼ぶ（2026-12-25）

## 決めたこと

ふつうのクラスに書いた `to_int`・`to_str`・`to_hash` を、`Eval.lean` を変えずに、読む前の書き換え（`ConvertPass`）で読めるようにする。

`[1, 2].first(i)` は、`i` が Integer でなければ、中で `i.to_int` を呼ぶ。意味論の組み込みはファイルのメソッドを呼ばないので、
メソッドの名前を変え、引数を渡す前に変換する。

```ruby
def to_int = @n            def __sr_to_int = @n
xs.first(i)                (t = xs; u = i; u = __sr_cv_first_1_0(t, u); t.first(u))
```

足した関数は、受け手が Array などの組み込みの値で、`i` がこの変換を持つクラスの値のときに `i.__sr_to_int` を呼ぶ。
変換を持たないクラスの値や、変換した値の種類が違うときは、CRuby と同じメッセージの TypeError を起こす。

### 表

どのクラスの、どのメソッドの、どの引数を、どの順で変換するかは、`ConvertTable` に1メソッド1語で書く。

| 書き方 | 意味 |
| --- | --- |
| `first:i` | 1つ目の引数を `to_int` で変換する |
| `tr:>ss` | 左から順に `to_str` で変換する（`<` なら右から） |
| `insert:!i-*` | 凍結を先に調べ、1つ目だけ変換し、残りはそのまま |

表にない組み込みのメソッドに変換を持つ値を渡すと、対象外で止まる。表に漏れがあっても、違う値にはならない。

`Integer(x)`・`String(x)`・`Hash(x)`、`"%d" % x`、`**x`、`a[i] += v`、`join`、`dig`、正規表現との比較は、決まりが違うので別に書いた。

### 読まない形

- 変換の途中で受け手の文字列が変わり、変わる前の長さや中身が結果に出るもの（対象外で止まる）
- 組み込みのクラスを開き直したファイル、組み込みのクラスを継承したクラスに書いた変換、`method_missing` や `define_method` のあるファイル
- 使った後にクラスを開き直して足した変換
- 必要な引数のある `def to_int(x)`、`==` も定義したクラスの `to_str`・`to_hash`

## 途中で見つけた、前からの誤り

- 意味論の `Integer("1f", -2**31)` の message が `invalid radix 2147483648` になる（CRuby は `invalid radix -2147483648`）。
  `Eval.lean` の誤りなので、ここでは直さない
- 固定した Spinel は、`a[i] += v` の `i` を1回しか変換しない（CRuby は読むときと書くときの2回）。報告の下書きを書いた

## 効果

`to_int`・`to_str`・`to_hash` の出てくる Spinel のテスト 353 本で、CRuby と一致するものが 26 本から 72 本に増えた。
一致しなくなったものはない。違う出力になったのは1本（`kernel_integer_negative_radix.rb`）で、上の message の誤りが出たもの。

## 確かめ方

- `harness/convert_check.rb` は、表のすべての行について、変換できる値・種類の違う値を返す値・変換を持たない値・変換の途中で受け手を変える値・
  例外を起こす値と、組み込みの値を引数の位置ごとに入れて、CRuby と意味論の出力を比べる。5,587 個の呼び出しのうち 4,684 個が同じで、
  違うものはなかった（796 個は対象外、107 個は読めない）。`make check` では 32 個に1個を流す
- `harness/source_rewrite_check.rb` を上の 353 本に流した。書き換わった 286 本の前後は全部同じだった（81 本は比べられない）。
  はじめは 28 本が違い、表にないクラス（IO など）・キーワード引数・評価の順の誤りが見つかった
- `tests/programs/argument_conversions.rb`・`shelf_slots.rb` で、CRuby・Spinel・意味論の一致を確かめた

## 残り

- `to_ary` を配列の比較や `flat_map` の中で呼ぶもの、`pack`・`bytesplice` の引数、Range の端の変換
- ブロックなしの `cycle(n)` など、後から変換するもの
- `Integer("1f", -2**31)` の例外の文は、意味論が `invalid radix 2147483648` を出す（CRuby は `invalid radix -2147483648`）。前からある意味論の誤りで、
  意味論の側で直すまで、書き換えた呼び出しは対象外で止める。止めなければ `kernel_integer_negative_radix.rb` が違う出力になる

## ほかの書き換えと重ねて見つかった誤り

2本のプログラムをつなげたものと、手で書いた短いプログラムで見つけた。`harness/rewrite_mix_check.rb` の FIXED に、もとになった形がある。

- `byteslice` に Range を渡すと TypeError になっていた。`[]` などと同じように、Range も受け取る
- 端が `to_int` を持つ値の Range（docs/decisions/2026-12-25-range-values.md の代わりのクラス）を添字にすると TypeError になっていた。端を左から変換して、
  組み込みの Range にする。CRuby は長さを変換より前に読むので、変換が受け手の長さを変えたら対象外で止める
- `raise(TypeError, "… #{x} …")` の文面を、変換を持つ値かどうか調べていた。式を埋めた文字列はいつも String なので調べない
- `Hash.new(capacity: "x")` は、initialize を置き換えた Hash でも TypeError になる（docs/decisions/2026-12-25-core-initialize.md）
- 代わりの Range や Time を入れた文面が読めないか、意味論が受け付けない名前を残すときは、その段だけを外して読み直す（`handed_program`）
