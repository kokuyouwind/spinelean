# 組み込みの例外クラスの new と、例外のオブジェクトのメソッド（2026-12-13）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md の Exception は 0.0% だった。試し書きの前置き `RuntimeError.new("boom")` を harness/ast.rb が
「組み込みのクラスの new」として断っていたため。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの

例外のオブジェクトは、意味論にもとからある値 `Value.exc c m r`（クラス名、メッセージ、StopIteration の result）で表す。
`rescue => e` で受けた例外と同じ値で、新しい値の種類は足さない。

| 書き方 | 意味論 | CRuby 4.0.4 |
| --- | --- | --- |
| `C.new`・`C.new(m)`（C は `raise C` に書ける組み込みの例外クラス） | ast.rb が `nil.%exc_new("C", m)` に読み、`.exc C m'`。m' は m が nil ならクラス名、String はそのまま、Integer・Symbol は `to_s`。ほかの値は意味論の対象外 | `exc_initialize`・`exc_to_s` |
| `inspect`（`p` も） | メッセージが空ならクラス名、改行を含めば `#<C:"…">`（メッセージの inspect）、ほかは `#<C: m>` | `exc_inspect` |
| `detailed_message` | 空のメッセージは `unhandled exception`、ほかは1行目の後ろに ` (C)`。最初の改行より後ろが空でなければ改行と残りを続ける | `rb_decorate_message` |
| `exception`・`exception(m)` | 引数なしは自分。引数があれば、メッセージを m にした写し（result も写す） | `exc_exception` |
| `==` | クラスが違うか、相手が例外でなければ false。同じクラスでメッセージが違えば false | `exc_equal` |

`message`・`to_s`・`puts`・式展開・`class`・`is_a?`・`raise e` はもとから意味論にある。`raise C.new(m)` は ast.rb が前から
`raise C, m` に読んでいる。

## 入れなかったもの

- `backtrace`・`cause`: `raise` したかどうかと、そのときの `$!` で決まる。意味論は例外のオブジェクトが `raise` されたかを持たないので対象外
- 同じクラス・同じメッセージの例外どうしの `==`: CRuby は backtrace も比べる（`raise` した場所が違えば false）。同じ理由で対象外
- NameError・TypeError・ArgumentError・KeyError とその下のクラスの `detailed_message`: `raise` したものには error_highlight と
  did_you_mean が行を足す（例: `raise e` の TypeError は `t (TypeError)\n\n  raise e\n        ^`）。対象外
- `exception(e)` に例外のオブジェクトを渡す形: 自分と同じオブジェクトなら自分を返すが、意味論は例外のオブジェクトの同一性を持たない
- `full_message`・`set_backtrace`・`backtrace_locations`: Spinel が動かない・出力が違う（features.md の「Spinel で動かず」）
- ユーザーが定義した例外クラス（`class E < StandardError`）の new はこれまでどおり
- Struct の `dig`: 引数がいくつでもよいメソッドで、Struct のメソッドは意味論のメソッド定義（可変長の引数がない）で書いている。
  `digO` に Struct を足すと、本体で `dig` を定義し直したときに CRuby と食い違う。メソッド表を見られるところで扱う必要があり、別に行う

## Spinel との差

- 改行を含むメッセージの `inspect` が、CRuby は `#<RuntimeError:"a\nb">`、Spinel は `#<RuntimeError: a\nb>`（メッセージをそのまま）

非公開の Artifact「Spinel バグ報告の下書き」に足した（tests/programs/exception_inspect_spinel_bugs.rb）。
