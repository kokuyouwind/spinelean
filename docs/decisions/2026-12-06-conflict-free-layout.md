# 2026-12-06 並行する変更がぶつかりにくい形にする

## 背景

これまでスレッドを1本ずつ進めてきたが、今後はスレッドを並べて進めたり、外から PR を受けたりする。
直近の 40 本のマージ（段階 9x〜114 と整理の PR）が触ったファイルを数えると、次のファイルを毎回のように書き換えていた
（`git log --first-parent --merges` の各マージの差分で数えた。数はマージの本数）。

| ファイル | 本数 | 書き換え方 |
| --- | --- | --- |
| `docs/trust-boundary/lemmas.md` | 34 | 表の末尾に行を足す |
| `CLAUDE.md` | 31 | ディレクトリ構成の `lean/SpinelSem/` の一覧の末尾に1ファイル1行を足す |
| `harness/targets.txt` | 30 | 末尾に1行足す（`bin/spinelean add`） |
| `lean/SpinelSem.lean` | 24 | import の末尾に1行足す |
| `docs/trust-boundary/statement-history.md` | 20 | 末尾に段落を足す |
| `docs/trust-boundary/semantics.md` | 17 | 末尾に節を足す |
| `lean/SpinelSem/Eval.lean` | 14 | 意味論の定義の中（場所は変更ごとに違う） |
| `docs/trust-boundary.md` | 13 | `harness/ast.rb` の段階ごとの読み替えを、1行の項目の末尾に足す |
| `reports/README.md` | 12 | 全件の表の末尾に行を足し、見出しの件数を書き換える |
| `lean/SpinelSem/DenoteProof.lean` | 6 | `dispatchO_congr` などの場合分け（`Eval.lean` の変更に付いてくる） |
| `Makefile` | 4 | 1行に並べた `.PHONY` と `check-static` などの前提に名前を足す |

上の6つと `docs/trust-boundary.md`・`reports/README.md` は、どれも「共有のファイルの末尾（か1行の末尾）に足す」形なので、
内容が関係なくても、並べて進めた2つの変更は必ず同じ場所でぶつかる。`Eval.lean`・`DenoteProof.lean`・`harness/ast.rb` は
意味論の定義そのものの変更で、触る場所が変更ごとに違うので、同じ場所を直すときだけぶつかる（避けられない場合に近い）。

## 決定

末尾に足す決まりをやめ、新しいファイルに書くか、名前の順の位置に入れる。`make check` の `layout-check`（`scripts/layout_check.rb`）が確かめる。

- **記録**: `docs/trust-boundary/` の lemmas.md・statement-history.md・semantics.md と、`docs/trust-boundary.md` の `harness/ast.rb` の段階ごとの
  読み替え（`docs/trust-boundary/ast-history.md` に移した）は、段階115 で閉じた。以後は `docs/trust-boundary/changes/<決定の記録と同じ名前>.md` に
  1変更1ファイルで書く（節は「補題と定理」「主張の変更」「意味論の範囲」「信頼する基盤」）。閉じた記録が変わっていないことは
  `scripts/frozen-docs.sha256` で確かめる。古い記録を変更ごとのファイルに分け直すことはしなかった。古い記録の行や段落には段階の印がない
  ものがあり、分けると誤って分ける恐れがあるのに、読む側の得はほとんどない
- **CLAUDE.md の一覧**: `lean/SpinelSem/` の補題のファイルを1ファイル1行で並べるのをやめ、中心のファイルだけを残した。各ファイルの役割は
  ファイルの先頭の `/-! # 見出し -/` に書く（ほぼすべてのファイルがもう持っていた。`UniqEnumLemmas.lean` には足した）。
  一覧は `ruby scripts/layout_check.rb --modules` で出す
- **一覧のファイル**: `lean/SpinelSem.lean` の import と `harness/targets.txt` の行を名前の順に並べ、`bin/spinelean add` もその位置に入れる。
  Lean の import の順は意味を持たない。targets.txt の順を使う処理はない（どれも全部を読むか、パスで引く）
- **報告の下書き**: 下書きごとの束と優先度を、`reports/README.md` の全件の表から各下書きの先頭の `> 束: Tn・優先度: X` の行に移した。
  束の表の「含む下書き」の列と件数の数字もやめた。一覧は `ruby harness/check_reports.rb --list` で出す。「回帰」と「分類」の列は、
  参照する側（`tests/programs/` の `# spinel-bug:` と `harness/fuzz.rb` の `report:`）から数える。`harness/upstream_check.rb` も
  下書きの先頭から読む（`harness/report_meta.rb`）。README を書き換えるのは新しい束を作るときだけになる
- **Makefile**: `.PHONY` を規則ごとに1行にし、`check-diff`・`check-static` の前提を1行に1つにした

## 変えなかったもの

- `Eval.lean`・`DenoteProof.lean`・`harness/ast.rb`。ぶつかるのは同じ定義を直す変更どうしで、ファイルを分けても減らない
  （`dispatchO` に場合を足せば `dispatchO_congr` にも足す必要があるのは、ファイルの分け方によらない）。
  `Eval.lean` の1行の名前の表（`rangeIterPlainNames` など）を1要素1行にする案は、並びを変えると定義の値が変わり、証明に響きうるので見送った
- 凍結した定理の主張と意味論の定義。この変更は記録と一覧の置き場所だけを変える
- `docs/trust-boundary.md` の注釈の表の `# spinel-bug:` の行の例の並び（直近で4回の変更。頻度が低い）
- `harness/` の CLAUDE.md の一覧（直近で5回の変更）

## 結果

- 1つの段階が書き換える共有のファイルは、`Eval.lean` などの意味論の定義と、名前の順に入れる2つの一覧の行だけになる。
  名前の順の一覧は、2つの変更がたまたま隣り合う名前を足したときだけぶつかる
- 移行は一度きりのスクリプトで行った（冪等。並行する段階115 のマージのあとで流し直した）
