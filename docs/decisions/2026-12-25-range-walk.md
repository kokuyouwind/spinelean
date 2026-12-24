# `Range#each` の定義し直しと、開き直した組み込みのクラスの残りを読む（2026-12-25）

## 決めたこと

組み込みのクラスを開き直す形のうち、まだ読めなかったものを、読む前の書き換えで広げる。意味論（`Eval.lean`）は変えない。

前の決定（[2026-12-23-core-class-rewrite.md](2026-12-23-core-class-rewrite.md) と [2026-12-24-implicit-callers.md](2026-12-24-implicit-callers.md)）は、
`Range#each` の置き換えには対応しないとしていた。CRuby の Range のメソッドの多くは中で each を呼ぶので、each だけを関数にすると値が変わるため。
この記録がそれを置き換える。

### `Range#each`

Range を包むクラスを1つ足す。Enumerable を include してあるので、`map`・`select` などは、意味論がもともと持っている
「each を定義したクラスの Enumerable」として動く（見やすく並べ直した）。

```ruby
class Range
  def each
    yield first
    yield last
    self
  end
end

(2..9).map { |x| x * 2 }
```

```ruby
$__sr_walk = 0

class Range__sr_walk
  include Enumerable
  def initialize(r)
    @r = r
  end

  def each
    if $__sr_walk.equal?(0)
      @r.each { |x| yield x }
      @r
    elsif $__sr_walk.equal?(1)
      yield @r.first
      yield @r.last
      @r
    end
  end
end

$__sr_walk = 1
Range__sr_walk.new((2..9)).map { |x| x * 2 }
```

どの each が効いているかは、文面から決めずに変数 `$__sr_walk` に入れる。`def each` や `undef each` を書いた文が動くたびに番号が変わるので、
条件の中の定義やメソッドの中の呼び出しも、そのときの定義に従う。

組み込みの each のままなら両端だけを見て答えるメソッド（`sum`・`min`・`first` など）は、番号を見て分ける。中で each を呼ぶ操作かどうかは、
CRuby で総当たりした表（`harness/implicit_callers.rb`）で決め、扱いを書いていない操作がファイルにあれば書き換えない。

### そのほかに足した形

| 元の形 | 読み方 |
| --- | --- |
| `Range.new(a, b)`・`Range.new(a, b, true)` | `((a)..(b))`・`((a)...(b))` |
| `m = c ? :f : :g` のあとの `x.send(m, …)` | 名前が f か g だけと文面から決まるので、2つの呼び出しに分ける |
| `class Object; def f = @x`（`@x = …`・`\|\|=` なども） | このファイルのクラスに足した読み書きのメソッドを通す。Array・Hash・String では、値ごとの表に持つ |
| `class Array; def take(n) = super(n + 1)`（Enumerable に届く super） | each を中の値に頼むクラス `Each__sr_core` のメソッドを呼ぶ |
| 引数の数が合わない呼び出し | CRuby と同じ文面の ArgumentError |
| 同じメソッドを2回以上定義し直したもの | 先の定義を `__sr_Range_width_r0` のように残し、その定義しか済んでいないところの呼び出しだけが先の定義を呼ぶ |

また、`harness/ast.rb` は、書き換えが足した関数のうち、どこからも呼ばれず、中身を読めないものを捨てる。

## 書き換えないもの

- `prepend M`。意味論で読めない理由がこれだけの 79 本を見ると、ほとんどが Array・Hash・String などの `initialize` にキーワード引数を足すもので、
  組み込みの `new` が呼ぶ `initialize` を置き換える仕組みが要る
- 例外クラスの `initialize`・`message`・`to_s` の定義し直し。処理系が投げる例外と、捕まえられずに終わるときの表示にも効くため
- `method_missing`・`respond_to_missing?`・`instance_eval`・`class_eval`・`undef`（Range#each を除く）・可視性を組み込みのクラスで変える形
- each が yield の値を使い、ブロックのない Enumerator もあるファイル。意味論の Enumerator の `to_a` は、ブロックの値が CRuby と違う

## 確かめ方

- Spinel のテストで読み方が変わった 100 本: 一致 84・対象外 15・読めない 1、不一致 0。main では一致 8 本だったので +76。一致しなくなったものはない
- `harness/core_reopen_check.rb`（`make check` の `core-reopen-check`）: Range の each を定義し直すプログラムと、メソッド・`@x`・super・再定義を重ねる
  プログラムをランダムに作り、書き換えの前後の CRuby と意味論で比べる
- 仕様: `lean/SpinelSem/Specs/RangeEndsEach.lean`

作る途中でこの検査が見つけた違いは、書き換えを直すか、書き換えない条件に入れた。例は、2回目の `undef each` が NameError になること、
`each_slice(n)` と `each_cons(n)` の n が Range の size で切り詰められること、`(..3).last(2)` は組み込みの each のままなら答えが出ること。

## 直した誤り: each を定義し直した後の `cycle`

中で何が呼ばれるかの表（`harness/implicit_callers.rb`）は、`cycle` を終わらない操作として測っていなかった。そのため、
each を定義し直した Hash（前から読めていた）と Range で、`cycle` が元の each のまま動いていた。ブロックの回数を限れば測れるので、
`cycle` も測るようにした。each を定義し直した Hash・Range の `cycle` は、読まない。

Hash の `merge`・`compact` と `**h` は、新しい Hash にインスタンス変数を写す。`@x` を持つように開き直した Hash のファイルにこれらがあれば、読まない。
