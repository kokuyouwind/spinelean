# `Enumerator.new { |y| … }` を、`each` を持つオブジェクトの Enumerator に書き換えて読む（2026-12-24）

## 決めたこと

`Enumerator.new` のブロックは、`y << v` で値を渡すたびに受け手のブロックを呼ぶ。`each` の中の `yield v` と同じ動きをする。
そこで、読む前の書き換え（[2026-12-23-source-rewrite.md](2026-12-23-source-rewrite.md)）で、ブロックの本体を `each` に持つクラスを作り、
そのオブジェクトの Enumerator にする。意味論（`Eval.lean`）は変えない。

```ruby
e = Enumerator.new { |y| y << n; y.yield(2) }          # 元
```

```ruby
class Enumerator__sr_1                                  # 読む形（実際は1行）
  def initialize(n) = @n = n
  def each
    n = @n
    yield(n)
    yield(2)
  end
end
e = Enumerator__sr_1.new(n).to_enum(:each)
```

意味論の Enumerator は、受け手とメソッドの名前を覚え、回すときにそのメソッドへブロックを渡す。受け手は組み込みの配列などのほかに、
利用者のクラスのオブジェクトでもよい。`to_a`・`first(n)`・`lazy`・`with_index`・`next` などは、すでにある定義がそのまま動く。
`first(n)` は途中で止めるので、終わりのない本体も読める。

### 書き換えの中身

| 元の形 | 書き換えた形 |
| --- | --- |
| `y << a << b` | `yield(a); yield(b)` |
| `y.yield(a)`・`xs.each(&y)` | `yield(a)`・`xs.each { \|x\| yield(x) }` |
| いつも値を2つ渡す `y.yield(a, b)` | `yield(a, b)`。`to_enum(:each_with_index)` にして、意味論に値が2つと伝える |
| 渡す値の数が混ざる本体 | 2つ以上なら配列1つに、なければ nil にまとめて渡す。受け手のブロックの引数が2つ以上あれば、Ruby が要素に分ける |
| 作る前に1度だけ代入した外の変数 | 値を `initialize` に渡す |
| ほかの外の変数 | 読み書きする lambda を渡す |
| self・`@x`・自分のメソッドを使う本体 | そのクラスのメソッド `__sr_gen_N` にして、`each` から呼ぶ |
| `next v` | `return v` |

### 選ばなかったやり方

- 意味論に、Proc と Enumerator::Yielder の値を持つ Enumerator を足す。どんな `y` の使い方も書けるが、`next` は回し直しのままなので読める
  プログラムはあまり増えない。`Eval.lean` の変更と、既存の証明の直しが要る
- `next` を、続きから回せるようにする。Fiber と同じく、途中で止めた計算を値として持つ必要がある。Fiber・Thread の設計と一緒に決める

## 書き換えないとき

- `y` を、値を渡すほかに使う（保存する、メソッドに渡す、`y.to_proc`、`y.yield(*xs)`）。または Proc の中から値を渡す
- `y << v` の値を、ほかの計算に使う。本体の値になるだけなら読む。それを表示するプログラムは、意味論の対象外で止まる
- `Enumerator.new(n)` のように大きさを渡す。`size` を呼ぶと、意味論の対象外で止まる
- `next`・`peek`・`next_values`・`peek_values`・`zip` を使うファイルで、本体が次のどれかをする。意味論の `next` は初めから回し直すので、2回起こるため
  - 出力、例外、外の変数の書き換え
  - `PURE` にないメソッドを呼ぶ
  - 後で変わりうる外の変数や、中身が変わりうる値を使う
- 値の数が混ざる本体で、`map { |v| … }` のように、引数が1つのブロックへ値をそのまま渡すメソッドを使う
- `feed`・`ObjectSpace` などを使う、または Enumerator・Object・Kernel・Enumerable を開き直す

## 確かめ方

- `harness/generator_check.rb`（`make check` の `generator-check`）: ランダムな本体と使い方で、元のプログラムを動かした CRuby と、書き換えて読んだ
  意味論の出力を比べる。800 本のうち、最後まで比べられた 524 本と、途中で意味論の対象外になった 60 本に違いはなかった。`--spinel` では、
  210 本のうち比べられた 144 本が Spinel とも一致した。回し直してよいかの判定を外すと、すぐに違いが出ることも確かめた
- `harness/source_rewrite_check.rb` を引数なしで: 書き換えた 5,658 本のうち、結果が毎回変わるなどで比べられない 227 本を除いて、全部同じだった
- `tests/programs/enumerator_new.rb`・`enumerator_new_next.rb`・`enumerator_new_endless.rb`

## 結果

`harness/coverage.rb spinel`、16,921 本（1本 30 秒）。

| 分類 | 前 | 後 |
| --- | ---: | ---: |
| 一致 | 4421 | 4442 |
| 不一致 | 0 | 0 |
| 仕様差 | 8 | 8 |
| fuel 切れ | 42 | 42 |
| 意味論の対象外 | 2331 | 2346 |
| 読めない | 10119 | 10083 |

「前」は、「後」から、`Enumerator.new` を使う 122 本の分類の変化を引いた数。この書き換えは、ほかのファイルには働かない。main の
docs/coverage/spinel.md（一致 4351）は、値オブジェクトのキー（PR #503）などを足した後に数え直していなかったので、比べる元にしていない。

`Enumerator.new` を使う 122 本では、一致が 0 本から 21 本に、読めないものが 121 本から 85 本になった。

## 残したもの

`Enumerator.new` を使う 122 本のうち、読めない 85 本の理由。1本に理由が2つ以上あれば、はじめに見つかったものに数える。

| 理由 | 本数 | `Eval.lean` の変更 |
| --- | ---: | --- |
| 上の「書き換えないとき」に当たる `Enumerator.new` | 30 | 値の数が混ざる本体と `y` を値として使う形は、Yielder の値があれば読める。`next` の途中の出力などは、続きから回す `next` が要る |
| `Fiber.new`・`Thread.new` などのブロック | 14 | 要る（設計から） |
| `*r` を持つブロックの引数など、残った引数の形 | 6 | 要らないものがある |
| `require`（ほかのライブラリ） | 3 | 形による |
| `enum_for`・`to_enum` を組み込みの値やこのファイルのクラスに使う | 5 | 要らない |
| 作った所で配列にしない `Enumerator::Lazy` | 2 | 要る |
| `Enumerator` を開き直す | 2 | 要る |
| `Fiber#resume` | 2 | 要る（設計から） |
| ほか（1本ずつ） | 21 | 形による |

読めるようになったが、意味論の対象外で止まるものは 15 本。`size`、`inject(:sym)` と初期値、`&f` で Proc を渡す `each` など、
書き換えとは別の、組み込みのメソッドの範囲が理由。

ブロックがないときに Enumerator を返す `return to_enum(:each) unless block_given?` は、いまは呼ばれたときに意味論の対象外で止まる。
同じやり方で Enumerator にできる。Spinel のテストでは 103 本が `to_enum` か `enum_for` を使う。
