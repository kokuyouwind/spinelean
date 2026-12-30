# クラス・モジュールの本体、可視性、自作の new の書き換えをやめる条件を狭める（2026-12-30）

書き換えの段があきらめる場所（`raise GiveUp`）を1か所ずつ効かなくして動かすと、Spinel のテストが一致まで届く場所がある。
そのうち、フックとクラス・モジュールの本体・可視性の段で止まるテスト 60 本を見直した。
条件は外さず、正しいと言える形にだけ狭める。読む側だけを直し、`Eval.lean` と定理の主張は変えない。

## 決めたこと

可視性と名前:

| 形 | 読み方 |
| --- | --- |
| `case x when e` が呼ぶ private の `===`、`1.step(5, 2)` と同じ名前の private のメソッド | 組み込みが中で呼ぶときは可視性を見ない。受け手が自作のクラスになりえない呼び出しは、そのまま |
| `alias reset initialize` と `public :reset` | `initialize` と同じ本体の def に書き下す。`public` がなければ private なので、外からの呼び出しは例外。書き下せないファイルでは、呼び出しを対象外で止める |
| `xs.map(&:hidden)`（hidden は private） | 要素ごとに調べる。断る要素に当たったら対象外で止める |
| `o.public_send("pu" + "b")` | 文字列だけの式なら、つないだ名前に直してから読む（新しい段 NameTextPass） |

自作の `new`・`allocate`:

| 形 | 読み方 |
| --- | --- |
| 組み込みの例外クラスを継承するクラスの `def self.new`・`def self.allocate` | 開いていない組み込みの例外の `new`・`allocate` は組み込みのもの。例外の写しは自作の `allocate` を呼ばない |
| `k.respond_to?(m)` を尋ねるために前の段が足した関数 | その関数を呼ぶところの名前だけを調べる |
| 条件の中や、後で動く def の中の `def Base.new` | まだ動いていなければ、組み込みの `new` を呼ぶ |
| `Pt = Struct.new(:x)` の `def self.new` の中の `allocate` | メンバーが全部 nil の値と同じ。自作の `initialize` があれば読まない |

クラスの本体とモジュール:

| 形 | 読み方 |
| --- | --- |
| `included(base)` の中の `return`・`yield` | フックから抜けるものだけであきらめる。中の lambda・def・`define_method` のブロックの `return` は、そこだけを抜ける |
| `class C; begin; def f = 1; end; end` | rescue も ensure もなければ、`begin` と `end` を外す |
| `extend self` のモジュールを include したクラス | メソッドは public のまま残るので、写しも public にする |
| 値にしたクラスの `k.new`・`k.nope`、自作の `method_defined?` | 値がモジュールなら対象外で止める。例外の文の `for class M` は、名前の長いほうから順に見て、モジュールだけを `for module M` に直す |
| `k::Nope`（どのクラスも持たない定数） | 組み込みとライブラリにもない名前なら、NameError になると読む |
| `remove_method :to_str` など | 上のクラスの同じ変換が見えるようになるので、`super()` を呼ぶ def に置き換える |
| 最後の使用より後の `undef` | その後でメソッドを呼ばなければ、消したことは結果に出ない |
| 条件の中の、引数のない `def f` を呼ぶ `f()` | まだ動いていなければ対象外で止める |
| `def helper(...) = target(...)` | def の中の def でも、文面の誤りとして扱わない |

Struct と例外:

| 形 | 読み方 |
| --- | --- |
| Struct のクラスの `x.instance_variables`・`x.display`・メンバーの `undef` | メンバーを入れる変数を一覧から除く。メンバーの読み出しを消す `undef` は、足した定義が使う名前でなければ読む |
| Struct のクラスを、`->(k) { k.new(1) }` のように作るだけの lambda に渡す | 引数を `k.new(…)` だけに使うなら、名前は見えない |
| 例外を受け取る変数と同じ名前の、ふつうの変数 | rescue が入れた変数だけを、例外として扱う |

効果（main と比べた数、足したテストを除く）: Spinel のテストの一致 +35 本（見直した 60 本のうち 34 本と、ほかに 1 本）、読めない → 対象外 4 本、
違う値と一致からの後退 0 本。表（docs/coverage/spinel.md）は後でまとめて数え直す。

## main に前からあった誤り

ランダム検査で、main にも前からある違う値が3つ見つかったので、一緒に直した。

- `x = self` の後で `x.class` を呼ぶと、main でなく nil の答えになっていた。main の値を、`self` を読む最初の文より前に作る
- `alias reset initialize` の `reset` を外から呼べていた。CRuby では private なので NoMethodError
- `Pt = Struct.new(:x)` を開き直した `def self.new(*a) = super` が、Pt の値を作っていた。CRuby では、`Struct.new` が Pt に入れた `new` を
  置き換えるので、`super` はクラスを作る `Struct.new` になる。この形は読まない

## 残り（どれも読まないか、対象外で止まる）

- 例外のクラスを値で受けて `Errno::ENOENT` などを渡す形、`send(*args)` の先がモジュールの関数の形
- シングルトンクラスの値、`Method#owner` やメソッドの順でクラスを見分ける形
- クラスの値の `class_eval` の中で組み込みのクラスを開く形
- フックの中で `super` の後に引数へ代入する形
- 上のクラスのメソッドを、下のクラスで開き直した順で呼び分ける形

## 検査

- `harness/class_stop_check.rb`（`make check` の `class-stop-check`）: 狭めた条件の境目の両側を作る 20 種類のランダムなプログラムを、CRuby と意味論で比べる
- `tests/programs/` の `body_stop_*.rb` 18 本と `spinel_bug_removed_to_str.rb`
- `make changed-programs` と、種を変えた `harness/rewrite_mix_check.rb`
