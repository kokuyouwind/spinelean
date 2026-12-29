# クラスの本体とメソッドの定義の残りの形を読む（2026-12-29）

クラス・モジュールの本体と、メソッドの定義の書き方の残りで止まる Spinel のテストを、読む側だけで減らす。`Eval.lean` と定理の主張は変えない。

## 決めたこと

| 形 | 読み方 | ファイル（`harness/`） |
| --- | --- | --- |
| `class << Row; alias saved []; end` のある Struct・Data のクラス | メンバーの読み書きと `initialize`・`inspect` を書いた、ふつうのクラスにする | `source_rewrite_record_aliases.rb` |
| 同じ名前のトップレベルの def もある、main の `def self.f` | `def __sr_main_f`。main とわかる呼び出しだけを移す | `source_rewrite_main_methods.rb` |
| `def o.f` のある o の `dup`・`clone`、`prepend` のあるクラスの o、`def (o).f` | `dup` は元のクラスの、`clone` は足したクラスの新しい値 | `source_rewrite_forms.rb`・`source_rewrite_same_forms.rb` |
| クラスの関数の `protected`、`class << self` の中の `protected`・`private` | 呼び出しのところで、受け手と呼ぶ側のクラスを見て例外を起こす | `source_rewrite_visibility.rb` |
| `private def to_str` など、見えない変換のメソッド | 印を消す。Ruby が中で呼ぶときは可視性を見ない | `source_rewrite_visibility.rb` |
| `K.send(:f)`・`send(:private_class_method, :f)`・`K.private_class_method(:f)` | 直接の形 | `source_rewrite_class_names.rb`・`source_rewrite_method_table.rb` |
| `super` を使うメソッドの `alias` | super を、次のメソッドの直接の呼び出しにしてから写す | `source_rewrite_super.rb` |
| `method(:f)` のあるファイルの `module_function`・モジュールの `private` | f がモジュールのメソッドの名前でなければ、これまでどおり書き換える | `source_rewrite_modules.rb`・`source_rewrite_visibility.rb` |
| `module Errno; X = 1; end`、受け手のない `const_defined?(:A)` | 別の名前のモジュール、文面から決まる答え | `source_rewrite_errno.rb`・`source_rewrite_constant_lookups.rb` |

Spinel のテストで、対象外か読めないから一致になったものは 41 本（0836748f と比べた数。違う値になったもの・一致でなくなったものは 0 本）。

## Struct・Data のクラスの別名

意味論の Struct・Data のクラスは、メンバーとインスタンスメソッドだけを持ち、クラスの側に別の名前の `[]` を持てない。既存の
`StructBasePass`（親のクラス `Struct__sr_base` を継ぐ形）に渡す案も試したが、読めるテストが少なかった。小さなふつうのクラスに
書き下すほうを選んだ。Struct にだけあるメソッド（`each`・`==`・`to_h` など）と、クラスの並びやメソッドの一覧を見せるものがあるファイルでは使わない。

## main の `def self.f`

トップレベルの `def f` はどのオブジェクトも持ち、`def self.f` は main だけが持つ。main では後者が先に見つかる。呼び出しの self が main かどうかは
文面で決める。トップレベルのふつうの def の中では決まらないので、そこで呼んでいれば読まない。def より前に動くかもしれない呼び出しは、
def が動いたかをグローバル変数で見る。

## 直した、前からの違う値

どれも main に前からあった。読む形を増やしたのではなく、違う値を出していたところを止めるか直した。

- トップレベルに `def private_class_method`・`def constants` など Module が持つ名前の def があると、クラスの本体とクラスの関数の中の
  呼び出しを、トップレベルの def の呼び出しと読んでいた
- ブロックの中から、後に書いたトップレベルの def を `f` と呼ぶと、NameError でなく NoMethodError になっていた
- 後に書いたトップレベルの def を `f { … }` とブロック付きで呼ぶと、例外の文の名前が `f&` になっていた
- `class << P` で自分の `[]`・`new` を定義した Data のクラス P の `P[1, 2]` が、その定義でなく組み込みの作り方に読まれていた（読まないようにした）
- メソッドを通して受け取った Method の `to_proc` の `parameters` が、書き換えで足した引数の名前（`x0`）を答えていた
- `upcase` などを自作したクラスがあるファイルで、US-ASCII かもしれない String の `upcase(:turkic)` が対象外で止まらず、違う値になっていた

## 残り

- Struct・Data のクラスの別名のうち、条件の中の `alias`、名前の表が見えるもの、`Struct.new` のクラスを継いで super で作るもの
- main や1つのオブジェクトのメソッドのうち、`extend`・`singleton_class`・`Marshal` と一緒に使うもの、`Class.new { … }.new` に足すもの
- クラスの値の `def self.<=>`・`def self.<`（`sort` や `min` が中で呼ぶ）
- 条件の中・式の途中の `class`、`method_undefined` のフック、組み込みのクラスの関数を呼ぶ super（`subclasses`・`ancestors` など）
