# ディレクトリの中身の列挙と、名前の型での検索を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-directories.md](../../decisions/2026-12-25-directories.md)。

## 補題と定理

`lean/SpinelSem/Specs/NewestBackup.lean`（`tests/programs/newest_backup.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

| 定理 | 内容 |
| --- | --- |
| **`program_output_input`** | 3つのファイルがあるディレクトリの中身がどの順（6 通り）で並んでいても、`.bak` で終わる名前のうち、いちばん後のものが選ばれる。両モード |
| `program_output` | 引数なしで起動したときの出力 |

`program_output_input` の前提は、引数が `.bak` であることと、順を決める整数の列が、6 通りのどれかを選ぶ2つの整数であること。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、`Dir` を開いて読むもの・`Dir.glob`・`Dir.chdir`・`File.fnmatch` に広がった。

## 信頼する基盤

- `harness/library_sources/directories.rb`: 代わりの `Dir` と、`dir.c` の手順を写した `glob`・`fnmatch`
- `harness/source_rewrite_files.rb`: 使うメソッドだけを置くこと、一時ディレクトリの名前が結果に出ないと判定すること

[ファイルの前提](2026-12-25-program-files.md)に、次の3つが加わる。どれも Lean の主張には出てこない。

1. **並ぶ順は、外の入力の列で決まる。** 本物がどの順で並べても、それを作る列がある。だから、すべての列についての定理は、どの順でも成り立つ。
   列を1つ決めた定理は、その順だったときのことだけを言う
2. 開いた `Dir` を頭から読み直すとき、中身が変わっていなければ、同じ順で並ぶ
3. `Dir.pwd` の値は、ほかの名前とぶつからない。その値が結果に出るときは止める

確かめているのは `harness/directory_check.rb`（毎回、新しい空のフォルダで動かす）と `harness/source_rewrite_check.rb`。
