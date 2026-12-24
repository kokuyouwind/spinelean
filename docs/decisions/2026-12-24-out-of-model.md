# 意味論の対象外で止まる形を、多いものから減らす（2026-12-24）

Spinel のテストには、読めるのに、動かすと意味論の対象外で止まるものが 2,346 本あった。止まる理由を種類ごとに数え、`Eval.lean` の
小さな変更で値を決められるものを、多い順に足した。基準は CRuby 4.0.4。Spinel と違う結果になるものは、対象外のまま残した。

## 足したもの

| 形 | 前 | いま |
| --- | --- | --- |
| `xs[1..3]`・`xs[i, n]`・`xs[1.9]`・`xs[1..2] = ys`・`slice!`・`values_at`（配列。Range は変数でもよい） | 端が Integer のリテラルなど、一部だけ | どれも値になる。変換できない引数は TypeError、範囲の外は IndexError か RangeError |
| `s[1..3]`・`s[1.7]`・`s[1, n]`・`s[/re/] = t`・`slice!`（String と Symbol） | 同上 | 同上 |
| `nil.length`・`3.upcase`・`"s".keys` | 対象外 | CRuby もそのメソッドを持たなければ NoMethodError |
| `3.respond_to?(:succ)` | 対象外 | 開いたクラスに足したメソッドと、CRuby の表で決める |
| `h.dup` | 対象外 | 新しい Hash |
| `sum` に数でない値、`[1.5, 2].count(2)`、`sum(0.0)` | 対象外 | `+`・`==` を順に当てた値。NaN との比較と、オブジェクトの `+` は対象外のまま |
| `2 ** -3`、`1 << 2.9`、`1 << nil` | 対象外 | Rational、切り捨てた数でのシフト、TypeError |
| ブロックなしの `each_index`・`each_entry`、`cycle(2)`・`permutation(2)` の表示 | 対象外 | Enumerator |
| `xs.find(-> { v }) { … }` | 対象外 | 見つからなければ引数の `call` の値 |
| `s.scan(/re/) { \|w\| w << "!" }` | `w` を書き換えられない | `w` は書き換えできる新しい String |

### CRuby が持たないメソッドの NoMethodError

意味論にない呼び出しは、CRuby では動くのかもしれないので、まとめて対象外にしていた。固定した CRuby に、組み込みのクラスのメソッドの名前を
尋ねて表にすれば（`lean/SpinelSem/CoreMethodData.lean`）、表にない名前は NoMethodError と言い切れる。表は `harness/tables_check.rb --update` が
作り、`make check` の `tables-check` が照合する。

次の名前は、表になくても対象外のままにした。

- private のメソッド（`nil.puts`）。メッセージが違う
- `to_json` のように、標準ライブラリが後から足す名前（`coreLibraryNames`）

### 選ばなかったやり方

- 引数の変換を、意味論に入る前の書き換えで済ませる。`Eval.lean` は変えずに済むが、`xs[i]` の i が Range かどうかは動かすまで決まらない。
  どの添字も場合分けに書き換えると、今ある仕様の Lean のコードが全部変わる
- 対象外の場合ごとに NoMethodError を足す。数が多く、CRuby と照合する方法もない

## 止まる理由の表

数え方: はじめに数えたときに対象外だった 2330 本（`Enumerator.new` の変更が入る前の main）を、はじめに止まった理由で分けた。「一致した」は、この変更でその理由がなくなり、最後まで CRuby と
同じ結果になった本数。つまり、それだけが理由だった本数にあたる。

| 形 | はじめに止まった本数 | 一致した | `Eval.lean` の変更 |
| --- | --: | --: | --- |
| `nil` に、持たないメソッドを呼ぶ | 120 | 79 | 要る |
| 配列の添字の読み書き・`slice!`・`values_at` | 105 | 88 | 要る |
| String・Symbol の添字の読み書き・`slice!` | 75 | 45 | 要る |
| 書き換えできる String への `<<`（`scan`・`each_char` などが渡す String） | 70 | 32 | 要らない（読み込みの側） |
| `sum`（数でない値・Float の初期値） | 36 | 13 | 要る |
| `Hash#dup` | 35 | 26 | 要る |
| `respond_to?`（組み込みの値） | 34 | 13 | 要る |
| ブロックなしの `each_index`・`each_entry` | 22 | 18 | 要る |
| 見つからないときの処理を渡す `find` | 16 | 11 | 要る |
| `count` | 14 | 7 | 要る |
| 負の指数・数でないシフトの幅 | 12 | 10 | 要る |
| `Range#eql?` | 7 | 4 | 要る |
| そのほか（`3.upcase` のような、CRuby も持たないメソッドなど） | — | 51 | 要る |

合わせて 397 本が一致した。どれも、前は対象外だったもの。

## 残したもの

| 止まる理由 | 本数 | 残した訳 |
| --- | --: | --- |
| Proc を `&` で組み込みのメソッドや `yield` だけのメソッドに渡す | 246 | ほかの変更で扱う（中身のわからない Proc） |
| `equal?`・`frozen?`・`compare_by_identity`・オブジェクトの `==` | 110 | 値の同一性を意味論に入れる設計が要る |
| int64 の外の整数リテラルと `rescue` の両方を含む | 92 | 今ある定理の主張を変える必要がある（下） |
| 端が Integer・Float・String でない Range | 42 | 値の表し方を変える設計が要る |
| メソッドの外の `self` | 40 | `main` を値にする設計が要る |
| 整数のあふれと `while`・`rescue` | 28 | Spinel の整数の型の決まり方しだい |
| `"%s" % obj`・`"#{obj}"` | 27 | オブジェクトの表示（番地）が要る |
| 大きい Rational・Complex | 26 | Spinel の固定長の計算を写す必要がある |
| `initialize` の中の proc | 23 | オブジェクトの作り方を変える設計が要る |
| ファイルのメソッドの `to_enum`・`enum_for` | 23 | ほかの変更（Enumerator）の後で見直す |
| Time | 23 | 設計の判断が要る（時刻・時差） |
| Thread・Fiber | 3 | 設計の判断が要る（並行） |
| File・IO・Dir | 2 | 設計の判断が要る（外の入力） |

ほかは、1つの理由が 14 本以下で、数えると 1048 本ある（`String#encoding`・名前のない制御文字の `chr`・`default_proc=`・
`deconstruct_keys`・`Symbol#to_proc` など）。

int64 の外の整数リテラルと `rescue` の両方を含むプログラムは、試作では、多倍長で動かしても固定長で動かしても結果が同じなら値にできた。
ただし `runProgram` の形が変わり、全体の出力の定理（`program_output_of_top`）の前提を足さないと証明が通らない。定理の主張を弱める変更になるので、
この変更には入れていない。

## 確かめ方

- `tests/programs/out_of_model_*.rb` と `replace_inner.rb` を、CRuby・Spinel・意味論で動かして比べた
- `make check` の `tables-check` が、メソッドの名前の表を CRuby と照合する

## 結果

対象外だった 397 本が CRuby と一致した。新しい不一致は 0 本で、増えた対象外もない。main 全体の本数は docs/coverage/spinel.md にある。

`find` の補題（`builtinEnumTarget_enumrFind`）が通らなかったことから、途中の版の誤りが1つ見つかった。`xs.each_with_index.find(-> { 9 }) { |x, i| … }` の
ブロックに、値の組ではなく1つ目の値だけを渡していた。`tests/programs/out_of_model_enumerators.rb` に足した。
