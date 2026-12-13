# Struct の添字・each_pair・eql? と Enumerable（2026-12-13）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md でいちばん対応率の低いクラスのうち、すでに意味論にあるクラスとして Struct（0.0%）を選んだ。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 0.0% の理由: 計測の不具合

harness/feature_coverage.rb は試し書きを CRuby で動くか確かめるために、ハーネス自身のプロセスの `TOPLEVEL_BINDING` で評価する。
Struct の試し書きは前置き `S = Struct.new(:a, :b)` を持つので、そのたびにハーネスのプロセスに定数 `S` ができる。
同じプロセスで読む `harness/ast.rb` は「組み込みの名前を開く・定数にする」の判定を `Object.const_defined?(name)` でしていたため、
`S` を組み込みの名前と見て、Struct のどの試し書きも「`S` は Ruby の組み込みの名前なので、クラス名にできません」で止めていた。
`feature_coverage.rb` 自身の `Probe`・`Item` も同じ理由で、このハーネスの中でだけクラス名に使えなかった。

ast.rb の判定を、読み込んだプロセスの状態によらない表にした。`harness/tables_check.rb --update` が、何も読み込まずに起動した
CRuby のトップレベルの定数の名前を `CoreMethods::CONSTANTS`（harness/core_methods.rb）に書き、ast.rb はその表を見る。
make check の tables-check が、いまの CRuby と表が一致するかを確かめる。

## 足すもの

計測を直すと Struct は 8.3%（メンバーの読み書き・to_a・to_h・members・each・inspect・to_s・== だけ）だった。
`Struct.new` が作るメソッド（`structMethods`）に次を足した。どれも意味論の式（`Expr`）の本体で書く。

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| `size`・`length` | メンバーの数 | `rb_struct_size` |
| `values`・`deconstruct` | `to_a` と同じ新しい配列 | `rb_struct_to_a` |
| `[]`・`[]=` | Integer（負なら長さを足す）・Symbol・String でメンバーを選んで読む・書く（`[]=` は書いた値）。Integer が範囲の外なら IndexError「offset k too small/large for struct(size:n)」、名前がなければ NameError「no member 'k' in struct」 | `rb_struct_pos`・`invalid_struct_pos` |
| `each_pair` | `[:x, 値]` を1つずつ渡して self を返す（ブロックの引数が2つなら組が分かれる） | `rb_struct_each_pair` |
| `eql?` | 同じクラスで、メンバーごとに `eql?` が真 | `rb_struct_eql` |
| Enumerable のメソッド | `include Enumerable` したクラスに写すもの（`enumerableMethods` など）をそのまま写す。`each` はメンバーの値を1つずつ渡すので、そのまま動く | Struct は Enumerable を include する |

Enumerable のメソッドは Struct のメソッドの後に置くので、`to_a`・`to_h`・`select` などは Struct のもの（またはどちらでも同じ値）が先に見つかる。
本体に書いた `def` はさらに前に置く（CRuby と同じく上書きになる）。`size` があるので `enumMoreMethods` は sized にする。

Enumerable の本体にまだなかった `compact`・`drop`・`each_entry`・`one?`（パターンの引数を含む）を `enumExtraMethods` にまとめ、
`include Enumerable` したクラスと Struct に写す。組み込みのクラス（Array・Hash・Range・Enumerator）の Enumerable の表には足さない
（それぞれ自分の版や `each` の置き換えがあるので、別に確かめる）。

## 入れなかったもの

- `[]`・`[]=` の Float・nil などの添字: Float は `to_int` で切り捨てる。nil は TypeError（Spinel は添字の型によって NameError。下の差）。意味論の対象外
- `dig`: 引数がいくつでもよいメソッドで、意味論のメソッド定義に可変長の引数がない。`to_h` のブロックつき・ブロックなしの `each`・`each_pair`（Enumerator）も対象外のまま
- `each_slice`・`each_cons`: `size` を定義するクラスの Enumerable と同じく意味論の対象外（本体の `def size` で `size` を定義し直せるため）
- Data は Enumerable を include しないので変えない

## Spinel との差

- `S.new(4).eql?(S.new(4.0))` が CRuby では false、Spinel では true（メンバーを `==` で比べている）
- Symbol と nil が同じ変数に入る添字の `s[k]`・`s[k] = v` が、nil のとき CRuby では TypeError「no implicit conversion from nil to integer」、Spinel では NameError「no member '' in struct」（いつも nil の `s[nil]` は一致する）

どちらも非公開の Artifact「Spinel バグ報告の下書き」に足した。
