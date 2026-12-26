# メソッドの定義のしかたの残りを読む（2026-12-27）

Spinel のテストのうち、メソッドの定義のしかただけが理由で読めないものは、2026-12-26 の数え直しで 245 本あった。1つの形を直しても
1〜8 本しか読めるようにならない形が並んでいる。本数の多い形から、読む前の書き換えで読む。`Eval.lean` と定理の主張は変えない。

## 新しく読む形

| 元の形 | 扱い | 段 |
| --- | --- | --- |
| `def x=(v)` を書いたクラスの `o.x += e` | `(t = o; t.x = t.x + (e))`。値は、代入のメソッドの返す値でなく足した結果。`self.x += e` は受け手を変数に入れない（private の `x=` も呼べる） | `OperandPass` |
| 同じ名前のメソッドが、関係のないクラスにだけある `f(1)` | `self.f(1)`。どちらも、なければ同じ NoMethodError | `BareCallPass` |
| 同じ形の、引数も括弧もない `f` | NameError を起こす | `BareCallPass` |
| モジュールのメソッドの中の、入れた先のメソッドの呼び出し | `self.f(1)` | `BareCallPass` |
| `class << self` の中の def、入れ子のクラスの関数の中の、どこにもない名前 | メッセージの self を、そのクラスとして書く | `BareCallPass` |
| 大文字で始まる名前の def（`def Integer(x)`・`def B_c`） | `__sr_name_Integer` に変える | `CapitalNamePass`（新しい段） |
| トップレベルの `def size` などと、`:size` の Symbol や、NoMethodError を受け取らない `rescue` のあるファイル | 名前を変える | `TopNamePass` |
| クラス自身の `new` と、`superclass`・`instance_exec` のあるファイル | 今までどおり名前を変える | `OwnNewPass` |
| `to_str`・`to_int` を持つクラスと、`class String; def loud = …; end` のあるファイル | 今までどおり変換を文面に出す | `ConvertPass` |
| 演算子を持つクラスと、`undef: :replace` のラベル・`sum`・`def max(&b) = @a.max(&b)` のあるファイル | 今までどおり演算子を文面に出す | `OperatorPass` |

下の4つは、読める形なのに、関係のない言葉がファイルにあるだけで断っていたもの。

意味論のメソッドの名前は、小文字か `_` で始まるものだけ。意味論を広げずに名前を変えるのは、`Integer("3")` のような受け手のない呼び出しの行き先
（Kernel の関数か、クラスの def か）を、文面から決めておけるため。決まらないとき、名前が見える書き方があるときは読まない。

## 読まないままの形

残りは1〜3本ずつなので見送った。

- ファイルを使う行と `to_str`・`to_path` が混ざるもの（8本）。ファイルの代わりのクラスに渡る前に、変換を書き出す必要がある
- `Struct.new(…) do def initialize …`・`Data.define(…) do def initialize …`（4本）
- `alias_method :orig, :new` のあるクラスの `self.new`（2本）、クラス自身の `<=>`（2本）
- 名前が実行時に決まる `send(m)` で、大文字の名前を呼ぶもの（4本）。意味論の名前の決まり（`isMethodName`）を広げれば読める
- 正しく読めるが、意味論の対象外で止まるもの: 中身のわからない Proc を `&b` で `Array#__send__` に渡す形（2本）、`frozen?` を尋ねる形（2本）

## 効果

読めない 6216 本のうち 34 本が、CRuby・意味論で一致した。違う結果になったものはない。

## 確かめ方

- `harness/definition_check.rb --kind forms`（`make check` の `definition-check`）: 上の形を混ぜたランダムな差分テスト。
  `coerce` をトップレベルに書いたファイルの `x *= "a"` で、例外が変わる誤りが見つかり、直した
- `harness/bare_call_check.rb`: 開き直した Struct・Data と、String に入れたモジュールの中の呼び出しを足した。
  書き換えの前後を全部のプログラムで比べて、あるメソッドを「ない」とみなす誤りが13本見つかり、直した後に足した
- `tests/programs/seat_counter.rb` と、その仕様 `lean/SpinelSem/Specs/SeatCounter.lean`
