# モジュールの中の `class ::C` を、トップレベルに出す（2026-12-24）

## 決めたこと

[入れ子のクラス・モジュールの書き換え](2026-12-23-module-rewrite.md)（`NamespacePass`）で、モジュールの中に書いた `class ::Integer` を、
トップレベルの `class Integer` として出す。前は `::` だけが落ちて、モジュールの中の別のクラスになっていた。

```ruby
module Units
  class ::Integer
    def tenfold = self * 10
  end
  LIMIT = 3
end
```

これは次のように読む（見やすく並べ直した）。この後、`CorePass` が `tenfold` を関数にする。

```ruby
module Units
end
class Integer
  def tenfold = self * 10
end
module Units
  LIMIT = 3
end
```

前の誤りは、読めるプログラムには影響していなかったとみられる。違う文面になるファイルは、どれも後で `harness/ast.rb` が断っていた。

## あわせて直した誤り

Spinel が断るプログラム（`test/reject/`）の書き換えと、`class ::A` を足した `harness/namespace_check.rb` で見つけた。

| 誤り | 直した後 |
| --- | --- |
| `class Thread; class Mutex` は組み込みの `Thread::Mutex`（`Mutex`）を開くのに、新しいクラスにしていた。読めて、違う値になっていた | 組み込みのモジュールがその名前の定数を持つときは書き換えない |
| `module Math` の中に入れ子にしたモジュールで読む `PI` を、外の `PI` にしていた | 同じ |
| `class B` を開き直した本体を前の `class B` に移すとき、間の本体の中の `module ::C` を見ていなかった。C の定義より前に `include C` が動く | 移さない |
| `def to_sym` があるファイルの `:"a#{x}"` を `"a#{x}".to_sym` にして、定義し直した `to_sym` を呼んでいた | 書き換えない |
| `extend` するモジュールに `alias` があると、書き換えが例外で止まった | 止まらない |

## 確かめ方

- `harness/namespace_check.rb` の生成器が、入れ子の中に `class ::A` を書くようにした。4つのシードで作った 20,000 本のうち、書き換わって動いた 1,471 本は
  全部同じだった。
- `tests/programs/nested_root_class.rb` で、CRuby・Spinel・意味論の一致を確かめた。
- `harness/source_rewrite_check.rb` を引数なしで流した。書き換えで文面が変わる 6,090 本の前と後を CRuby で動かし、比べられない 254 本を除いて全部同じだった。
- Spinel の `test/reject/` の 843 本も同じ検査に渡した。前は書き換えが例外で止まり、最後まで動かなかった。直した後に残る違いは2本（定数に代入した
  `String` を開く形、`Struct.new` のブロックで定義し直す `Enumerable` のメソッド）で、どちらも `harness/ast.rb` が断る。
