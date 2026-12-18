# パターンマッチ case/in・in・=> に対応する（2026-12-18）

ユーザーの依頼（文法のカバー率を上げるため、中に閉じた未対応の文法を優先して入れる。最初は `case/in`）に沿って、
パターンマッチ `case/in`・`式 in パターン`・`式 => パターン` を spinelean の Ruby に入れた。基準は CRuby 4.0.4。

## 持ち方: 既存の式への読み替え

Expr に構成子は足さず、`harness/ast.rb`（読み替えは `harness/ast_pattern.rb`）が、CRuby がパターンをコンパイルする手順
（compile.c の `iseq_compile_pattern_each`）を既存の式（`if`・`&&`・`||`・代入・メソッドの呼び出し・`while`・`raise`）に読み替える。
読み替えは信頼する基盤に入る。代わりに評価の規則と凍結した定理は変えずに済み、既存の補題でパターンマッチを使うメソッドの仕様を証明できる。
読み替えの正しさは CRuby・Spinel・意味論の差分テスト（tests/programs/pattern_match*.rb）で確かめる。

意味論に足したのは、例外クラス `NoMatchingPatternError`（`StandardError` の下）と `NoMatchingPatternKeyError`（その下）（`excParent`）と、
値のパターンでよく起こる比べ方の2つ: `String#===`（`eql?`）に Array・Hash・Range を渡すと false、Integer・Float・String の Range の
`===`（`cover?` など）に Array・Hash を渡すと false（どちらも前は意味論の対象外。CRuby は `to_str`・`<=>` が使えずに false で、
Array・Hash はそれらを書き換えられない）。

`v.respond_to?(:deconstruct)` は、意味論の `respond_to?` が組み込みの値を扱わないので、`deconstruct` を持つクラスを並べた
`is_a?` で調べる: 組み込みは CRuby 4.0 でそれを持つ Array・MatchData（`deconstruct_keys` は Hash・MatchData・Time）、ほかは
このファイルの Struct・Data のクラスと、`deconstruct`（`deconstruct_keys`）を `def` したクラス・モジュール（include したモジュールの
メソッドも数える。継承したクラスは `is_a?` が拾う）。private にしたものは読まない。

パターン `pat` を値 `v`（隠れた変数）に当てる式は、合えば truthy、合わなければ false になり、変数の束縛は副作用として起こる。

| パターン | 読み替え |
| --- | --- |
| 値 `1`・`"a"`・`:s`・`nil`・`1..5`・`/re/`・定数・`^x`・`^(e)` | `pat === v` |
| クラス・モジュールの名前 `Integer`・`Foo` | `v.is_a?(C)`（Module#=== と同じ） |
| 変数 `x`・`_` | `x = v` して true |
| `p => x` | p に合えば `x = v` |
| `p \| q` | `p \|\| q` |
| `in p if g`・`in p unless g` | `p && g`・`p && !g` |
| 配列 `[a, *r, b]`・`C[...]`・`C(...)` | `C === v`、`deconstruct` を持つか、`d = v.deconstruct`（Array でなければ TypeError）、長さ、要素ごと。`*r` は `d[前の数, 残りの長さ]` |
| find `[*, x, *]` | 長さを比べ、先頭の位置を 0 から順に `while` で試す。合えば前後の `*` を束縛 |
| Hash `{k: p, k2:, **r}`・`C(k:)` | `deconstruct_keys` を持つか、`d = v.deconstruct_keys([:k, :k2])`（`**r`・`**nil` があるときとキーのない `{}` は nil。Hash でなければ TypeError）、キーごとに `d.key?(k)` と `d[k]`。`{}` は `d.empty?`、`**r` は `d.except(キー)`、`**nil` はその残りが空 |

- 対象の式は1回だけ評価して隠れた変数 `%pm<i>` に入れる。ほかの隠れた変数も `%` で始まる名前（Ruby の変数と重ならない）
- case/in・`in`・`=>` のいちばん外側（`|`・`=>`・ガード・定数の中を含む）の配列・find のパターンは、deconstruct の結果を
  1回の照合で1回だけ求めて使い回す（パターンが1つでも `|` の左右で使い回す）（CRuby の deconstruct のキャッシュ。ユーザーのクラスの `deconstruct` を呼ぶ回数が CRuby と同じになる）。
  `deconstruct_keys` は使い回さない（CRuby も毎回呼ぶ）
- 合わなかったパターンの途中までの束縛は残る（CRuby と同じ）
- `$~`・`$1` を読むスコープでは、Regexp でありうる値のパターン（正規表現・定数・`^x`・`^(e)`）は読まない。`Regexp#===` は
  `$~` を書くが、読み替えた `===` の呼び出しは書かないため（明示的な `===` の re_setter_check と同じ扱い）。
  メソッドの既定引数も本体と同じスコープで調べる（前は既定引数の `=~`・`sub` なども調べておらず、意味論が CRuby と違う `$1` を返した）

## 合わないときの例外

- 合う枝がなく else もなければ `NoMatchingPatternError`（メッセージは対象の inspect）
- パターンが1つだけの形（else のない1つの `in` の case と `=>`）は、CRuby と同じく最後に合わなかった理由をメッセージに入れる
  （`7: String === 7 does not return true`・`length mismatch (given 2, expected 1)`・`does not respond to #deconstruct`・
  `guard clause does not return true`・`rest of {b: 2} is not empty`・`does not match to find pattern` など）。
  キーがなくて合わなかったときは `NoMatchingPatternKeyError`（`key not found: :b`）。読み替えは失敗のたびに理由を隠れた変数に書く
- `式 in パターン` は例外を起こさず true・false

## 意味論の対象外・読まないもの

- 対象のない `case`（`case; in ...`）は構文エラーなので扱わない
- Hash のパターンのキーが Symbol のリテラルでないもの・`**` だけの残り、パターンに書けるほかの形（式展開つきの文字列・
  lambda・`^@x` 以外の固定）で `harness/ast.rb` が読まないものは「読まない」
- `deconstruct_keys` を持つ Struct・Data・MatchData・Time の Hash のパターンは、意味論がそれらの `deconstruct_keys` を
  持たないので、呼んだときに意味論の対象外（メソッドがない）になる。配列のパターンは Array・Struct・MatchData の
  `deconstruct`（意味論にある）とユーザーのクラスの `deconstruct` を呼ぶ
- `NoMatchingPatternKeyError#key`・`#matchee`

## Spinel との差（下書き reports/2026-12-18-pattern-matching.md）

- 同じメソッドで同じ名前を `*rest` と `**rest` に使うと、Hash の残りが nil になる
- 合わなかったパターンの途中までの束縛を残さない（`in [q, 3]` が合わなくても CRuby は q に 1 を入れる）
- `^(e)` が合わないときのメッセージに理由を入れない
- case/in の枝ごとにユーザーのクラスの `deconstruct` を呼び直す
- 入れ子の Hash のパターン（`{user: {name:, **others}}`）の `**rest` が nil になる
- 1つのパターンの `|` の左右で `deconstruct` を呼び直し、2回目の値で右が合ってしまう
- 名前のない `**` の Hash のパターンで `deconstruct_keys` に nil を渡す（CRuby はキーの配列）
- `deconstruct` が Array 以外を返しうるクラスは、Spinel が型を決められず C のコンパイルエラーになる（CRuby は TypeError）。
  意味論は CRuby と同じ TypeError を出すが、差分テストには入れていない

テストプログラム tests/programs/pattern_match.rb・pattern_match_spinel_bugs.rb。
