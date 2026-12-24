# 2026-12-24 並行する変更がぶつかりにくい形にする（2回目）

## 背景

docs/decisions/2026-12-06-conflict-free-layout.md の決まりの後も、読む前の書き換えを広げる PR を並べて進めると、毎回同じところでぶつかった。
ぶつかるたびに main を取り込んで `make local-ci`（11〜13 分）をやり直すことになる。
2026-12-23 19:35 JST からの 90 回のマージについて、2つの親をもう一度マージして、ぶつかったファイルを数えた（`git merge-tree`）。

| ファイル | 回数 | ぶつかる場所 |
| --- | --- | --- |
| `docs/trust-boundary.md` | 19 | 読む前の書き換えを説明する2行（2,296 字と 3,061 字。書き換えが増えるたびに行の中へ書き足す） |
| `docs/coverage/spinel.md` | 11 | 全体の件数と理由の表（数え直すと必ず変わる） |
| `docs/trust-boundary.en.md` | 10 | 上の2行の英語 |
| `spinelean.gemspec` | 9 | harness のファイルを並べた1行 |
| `harness/source_rewrite.rb` | 7 | `PASSES` の1行、先頭の説明の表、末尾の `require_relative` |
| `CLAUDE.md` | 6 | `harness/` の一覧（隣り合う行） |
| `CHANGELOG.md` | 6 | Unreleased の同じ位置に項目を足す |
| `Makefile` | 5 | `check-diff` などの末尾に足す |
| `docs/spinelean-getting-started.md`・`.en.md` | 3・3 | 場所は変更ごとに違う |
| `harness/ast.rb`・`Eval.lean`・`source_rewrite_forms.rb` | 2・1・1 | 同じ定義を直した変更どうし |

## 決定

- **`docs/trust-boundary.md` と英語版**: 書き換えごとの説明を `docs/trust-boundary/source-rewrite.md`・`source-rewrite.en.md` に移して閉じ、
  2行には、全体の説明と検査の方法、`ARGV`・標準入力・`ENV` についての定理の前提だけを残した。以後の書き換えは changes/ に書く。
  移しただけで、信頼する基盤の説明は減らしていない
- **`docs/coverage/spinel.md`・`bootstrap.md`**: ほかの変更と一緒に書き換えない。増えた数は PR の説明と決定の記録に書き、表は main の上で
  まとめて作り直す。`features.md` は項目ごとに1行で、90 回で1度もぶつかっていないので、今までどおり PR ごとに作り直す
- **`spinelean.gemspec`**: `bin/spinelean` から `require_relative` をたどって集める。`harness/*.rb` を全部入れる形にすると、
  検査用のファイル（`source_rewrite_check.rb` など）まで gem に入る
- **`harness/source_rewrite.rb`**: `PASSES` を1行に1つにし、先頭にあった説明の表を同じ行のコメントに移した（表には `StructKeywordPass` と
  `BuiltinKeywordPass` が抜けていた）。`require_relative` は名前の順にし、読み込む順が要る6つのファイルは、使うファイルを自分で読み込む
- **`CHANGELOG.md`**: リリースしていない変更は `changelog.d/` に1変更1ファイルで書き、リリースのときに移す
- **`Makefile`**: `check-diff`・`check-static`・`check-multi` の前提を名前の順にする
- **`CLAUDE.md`**: 書き換えの段ごとのファイルを1行にまとめ、`harness/` の新しいファイルを足さない。役割はファイルの先頭のコメントに書き、
  一覧は `ruby scripts/layout_check.rb --harness` で出す

どれも `make check` の `layout-check` が確かめる。CI の設定は変えていない。

## 変えていないことの確かめ方

- `PASSES` の並び（47 段）と、gem に入るファイルの一覧（48 個）は、変更の前後で同じ
- `SourceRewrite` の下の全部のクラスについて、祖先・メソッド（どのファイルのどの定義か）・定数の値が、変更の前後で同じ
- `docs/trust-boundary.md` の2行の文は、文ごとに、新しい2行か `source-rewrite.md` のどちらかにある

## 残るぶつかり方

- `PASSES` の同じ位置に段を足す変更どうし。順に意味があるので、人が順を決める
- `docs/spinelean-getting-started.md` の同じ行、`Makefile` の検査の規則を同じ位置に足す変更どうし、意味論の同じ定義を直す変更どうし
- 表を作り直す間隔は決めていない。その間、`docs/coverage/spinel.md` と README の件数は main より古い
