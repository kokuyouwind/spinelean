# 値として使う require と、date のライブラリ、配列の中の `*` を読む（2026-12-25）

## 決めたこと

読めない Spinel のテストのうち、`require`・式の中の `class`・Array の開き直し・配列の中の `*` を理由にするものを調べ、
`Eval.lean` を変えずに書き換えで読めるものを読む。

### require（`harness/source_rewrite_requires.rb`）

これまで読めたのは、トップレベルに書いて値を使わない `require` だけだった。

| 書き方 | 読み方 |
| --- | --- |
| `p require("set")` | `false`。CRuby が起動のときに読み込んでいるもの（set・monitor・thread・rational・complex・enumerator・fiber・rbconfig） |
| `x = require("json")`・`require "json" if c` | はじめの1回だけ `true` になる式。どれを読み込んだかはグローバル変数で覚える |
| `require "no/such" rescue 1` | LoadError。文は CRuby と同じ `cannot load such file -- no/such` |
| `require(name)` | 文面にある名前と、文面にあるフォルダの下の名前だけを決める関数。ほかの名前は意味論の対象外で止まる |
| `rescue LoadError => e` の `e.path` | 例外の文から取り出す |

- 名前のファイルがないかどうかは、書き換えを動かす CRuby 4.0.4 の `$LOAD_PATH` と gem で調べる
- time は date を、tempfile は tmpdir・delegate などを一緒に読み込む。`require` の値が変わるので、この組を表に持つ。
  ほかに何を読み込むかを調べていないライブラリの値は読まない

### date（`harness/library_sources/date.rb`）

`Date` を spinelean の Ruby で書き、`require "date"` の代わりに入れる。ユリウス通日と、グレゴリオ暦が始まる日を持つ。

| 読むもの | 読まないもの・意味論の対象外で止まるもの |
| --- | --- |
| `new`・`jd`・`ordinal`・`commercial`・`valid_*?`・`leap?` | `DateTime`、`to_time`・`to_datetime`、`Date.today` |
| 足し算・引き算・`>>`・`<<`・`next_month` など | 整数でない日数（`d + 0.5`） |
| 年月日・曜日・`cweek`・`yday`・`ajd`・暦の切り替え | `class Date` の開き直しと継承 |
| `<=>`・`==`・`===`・Hash のキー・Range・`step`・`upto` | 整数でも Date でもない値との `===`、ブロックのない `step` |
| `strftime`・`to_s`・`inspect`・`httpdate` など | 幅の指定（`%5d`）、知らない指定 |
| `parse`・`iso8601`・`strptime` の、年月日が数字の形 | 月の名前など、ほかの形 |

- `Date::Error` の名前がどこに出るかを追えないファイルでは、正しくない日付を意味論の対象外にする
- 使うメソッドだけを入れるので、使わない定義でファイルが重くならない

### 配列の中の `*`（`harness/source_rewrite_splat_forms.rb`）

| 書き方 | 読み方 |
| --- | --- |
| `[*"a".."e"]`・`[*(1..)]`・`f(*xs.each_slice(2))` | `*(…).to_a`。書き換えなくても読めるファイルにも使う（これまでは対象外で止まっていた） |
| `Hash[*xs]` | 値が1つのとき・偶数個のとき・奇数個のときを CRuby と同じに分ける関数 |
| `singleton_class.attr_accessor(*NAMES)`・`attr_reader(*names)` | 名前を並べた `attr_*`。名前の配列が文面から決まるときだけ |

オブジェクトが端の Range は、クラスの定義より前に Range を使うファイルも読めるようにした（`harness/source_rewrite_range_values.rb`）。

## 読まないもの

式の中の `class` と、Array の開き直しは、残りのテストを1本ずつ見た。原因がどれも違い、1つの直しで読めるのは1〜2本なので、手を付けない。

- `[(class K; def m = 1; end; 0)]` のように値の中で `method_added` のフックが動くもの
- 条件の中で Integer の `==` や Symbol の `to_str` を定義するもの
- Array の `inspect` を定義し直すもの（入れ子の表示の全部に効く）
- 組み込みの例外クラスの `initialize` を定義し直すもの（Ruby の中から起きる例外でも呼ばれる）

## 確かめ方

- `harness/library_check.rb`（`make library-check`）: `require` の値と Date のランダムなプログラムを、CRuby（本物の date）と意味論で動かして比べる。
  暦の変わり目・紀元前・年の終わり・うるう日に寄せる
- `harness/splat_super_check.rb` の `--kind forms`: 配列の中の `*`
- `tests/programs/library_date.rb`: CRuby・Spinel・意味論で一致する例

`library_check.rb` で、`day_fraction` が 0 でなく `(0/1)` になる誤りを見つけて直した。

## 結果

この書き換えだけの前後を `tests/programs` と Spinel のテスト 18,155 本で比べると、読み方が変わったのは 37 本。

| 前 | 後 | 本数 |
| --- | --- | --- |
| 読めない | CRuby と一致 | 17 |
| 読めない | 意味論の対象外で止まる | 6 |
| 対象外 | 一致 | 2 |

読めなくなったもの・違う結果になったものはない。

重なりの検査（`rewrite-mix-check`）で、Method の値も使うファイルの `x.eql?(y, &b)` がブロックを落とす前からの誤りも見つかり、直した
（`harness/source_rewrite_methods.rb`）。次の2つは意味論の側の誤りで、`Eval.lean` を変えるときに直す。

- `(1..4).first(6, 3)` の例外の文が `expected 0..1` になる（CRuby は `expected 1`。`last` も同じ）
- `sort` のブロックが表示をすると対象外で止まるが、止まる前に、CRuby と違う順の表示が残る
