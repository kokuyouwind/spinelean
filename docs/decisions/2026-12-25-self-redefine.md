# 自分を定義し直すメソッド、Proc の写し、自作の merge がある所の Hash#merge を読む（2026-12-25）

## 決めたこと

`Eval.lean` は変えずに、書き換えで読む。

| 元の形 | 扱い | ファイル |
| --- | --- | --- |
| `def self.f; m = {}; define_singleton_method(:f) { m }; m; end` | ブロックをクラスごとに覚え、次の呼び出しでは、自分から上のクラスへたどって、はじめに見つけたブロックを呼ぶ | `source_rewrite_self_redefine.rb` |
| `d = pr.dup; d.equal?(pr)` | 別々に作ったとわかる Proc どうしの `equal?` を、文面から決まる答えにする。残った `pr.dup` は、前からある読み方で pr そのものになる | `source_rewrite_proc_same.rb` |
| 自作の `merge` もあるファイルの、何行かのブロックを付けた `x.merge(o) do … end` | 受け手が Hash のときと、ほかのときの2つの枝に書く。2つ目の枝のブロックを1行にして、行の数を保つ | `source_rewrite_forms.rb` |

## 定義し直したメソッドの探し方

`define_singleton_method` は、呼ばれたクラスの特異クラスにメソッドを足す。下のクラスは、いちばん近い上のクラスのものを使う。
`Users.table` を先に呼び、`Admins < Users` で `Admins.table` を呼ぶと、`Users` のものが返る。書き換えた関数も同じ順にたどる。

このとき、元の `def self.f` に着くのは、たどっても見つからなかったときだけになる。CRuby では、`Registry.table` を呼んだ後は `Registry` の `def` が
置き換わるので、同じことになる。

## 読まないとき

- ブロックが self を使う（受け手のない呼び出し・`@x`・`super` など）。`define_singleton_method` のブロックの self は、覚えたときのクラスではなく、
  呼ばれたクラスになる
- 同じ名前を、ファイルのほかのところ（`def`・Symbol・文字列）でも使う
- メソッドやブロックに引数がある
- モジュールの `def f` は、1つのクラスだけが `extend` するとき以外
- `equal?` の答えが文面から決まらない Proc（2度以上代入した変数、くり返しの中で作ったもの、引数で受け取ったもの）が1つでもあれば、`pr.dup` は読まない

## 効果

Spinel のテストは、新しく7本が一致した（うち2本は、Spinel が受け付けないプログラムの `reject/` にある）。

## 残り

- クラスの関数の中で、ほかの名前のメソッドを作る `define_method`・`define_singleton_method`（`def self.mk(n) = define_method(:m) { n }`、2本）、
  自作の `define_method` を文字列から作った名前で定義する形（1本）
- `Proc#hash`・Proc をキーにする Hash（1本、`Eval.lean`）、`Proc#source_location`（1本）
- `ENV.merge!` に `&` で渡す形（1本）。`equal?` があるファイルで、キーを読むかもしれない Proc を `merge` に渡す形（2本）

## 確かめ方

- `harness/self_redefine_check.rb`（`make check` の `self-redefine-check`）: 3つの形を CRuby と意味論で比べる
- `tests/programs/memo_redefine.rb`・`proc_copies.rb`・`merge_own_block.rb`: CRuby・Spinel・意味論で比べる
- `lean/SpinelSem/Specs/QuadrupleCopy.lean`: Proc とその写しを続けて呼ぶメソッドの仕様
