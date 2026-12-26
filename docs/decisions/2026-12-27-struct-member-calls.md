# 2026-12-27 `class X < Struct` のメンバーを「どこにもない名前」と読み違えない

## 困っていたこと

```ruby
class Opts < Struct
  def each
    yield a
  end
end
S4 = Opts.new(:a, :b)
```

`a` は `Opts.new(:a, :b)` が作るクラスのメソッドで、`Opts` にも `Struct` にもない。#587 で「上のクラスにない名前」の判定を広げたとき、
BareCallPass がこれを NameError を起こす式に書き換えるようになった。Spinel のテスト `struct_written_each_enumerable.rb` の書き換えた文面が
CRuby で違う動きになり、main の全体チェックの `source-rewrite-check` が落ちた。

このテストは別の文面で読むので、意味論の結果は正しい。値を間違えるプログラムは、いまのところ見つかっていない。

## 決めたこと

上のクラスをたどって `Struct` か `Data` に着いたら、インスタンスのメソッドは「持つかもしれない」とみなし、書き換えない。

## 確かめたこと

- `struct_written_each_enumerable.rb` の書き換えの前後が、CRuby で同じになった
- `bare-call-check` に、この形のクラスを足した
