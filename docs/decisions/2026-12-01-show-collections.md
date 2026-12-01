# 2026-12-01 BalasRuby 段階21: 配列と入れ子のコレクションの表示（puts・to_s・inspect）

## 背景

段階20 で Hash の `puts`・`to_s` を入れたが、配列の `puts`・`to_s` と、配列・Hash を値に持つ Hash の表示は意味論の対象外のままだった。
配列を作るプログラムは結果を `puts a` や `"#{a}"` で出すことが多く、ここが対象外だと、配列を使うプログラムの多くが最後の出力で
意味論から外れてしまう。PR #34 の「次にやること」（Hash の `each_with_index`、入れ子のコレクション、`each` の中の `delete` など）のうち、
「ツールとして使える完成」に一番効くのはこれだと判断した。新しい型・構文は足さず、既存の型（配列・Hash・Integer・Float・String・nil・
真偽値・Range）の表示を足すだけにした。

CRuby 4.0.4 と固定した Spinel で、下の挙動を1つずつ確かめた（`tests/programs/show_basic.rb`・`show_recursive.rb`・
`spinel_bug_puts_recursive_array.rb`・目標プログラム `show_table.rb`）。

## 決めたこと

1. **配列の `to_s`・`inspect`・式展開**: `[e1, e2]`（要素は `inspect`。空なら `[]`）。要素の配列・Hash も入れ子で表示する（`inspectV?`）。
   Hash の `to_s`・`inspect`・`puts`・式展開も同じ関数にして、値に配列・Hash を持てるようにした（段階20 の `hashInspect?` は置き換えた）
2. **自分を含む配列・Hash**: CRuby の `rb_inspect` は `rb_exec_recursive` で表示の途中のオブジェクトを覚え、また出てきたら `[...]`・`{...}` を出す。
   意味論は表示している途中の番地のリスト `stk` を持って同じことをする。入れ子の深さの上限（fuel）はヒープの大きさ + 1
   （`stk` の番地はどれも違うヒープの番地なので、深さはそれで足りる。足りなければ none ＝ 対象外で、安全側）
3. **配列の `puts`**: CRuby の `io_puts_ary` は要素ごとに `puts` を呼ぶので、入れ子の配列は平らにして1要素1行（`putsLinesV?`）。
   空の配列は何も出さない（`puts []` は空の行を出さない。2026-12-01 に CRuby 4.0.4 で確認）。nil は空の行、Hash の要素は `inspect` の1行。
   `puts` の再帰の表は `inspect` の表とは別（CRuby は表を呼んだメソッドごとに持つ）なので、Hash の要素は新しい表から `inspect` する
   （`k = {}; y = [k]; k[1] = y; puts y` は `{1 => [{...}]}`。`show_recursive.rb`）。自分を含む配列は `[...]` の1行
4. **Spinel の違い**: 自分を含む配列の `puts` で、Spinel は1段深く出してから `[...]` を出す。`to_s`・`inspect`・`puts [b]` は CRuby と同じ。
   CRuby の挙動がはっきりしていて Spinel 側の不具合と考えられるので、意味論は両モードとも CRuby どおりにし、
   `reports/2026-12-01-puts-recursive-array.md` に下書きした（`# spinel-bug:`）
5. **値の `inspect` と `to_s`**: Integer・Float・String（ASCII だけ）・nil・true・false・Range の `inspect`、nil・true・false・String・Range の `to_s` を足した。
   String の `inspect` は段階20 の `strInspect?`（evalSend から使うため、定義を前に移した）
6. **`harness/ast.rb`**: `SENDS` に `inspect` を足した。`puts`・式展開・`to_s` は元から読めた
7. **一般の定理 `DenoteCorrect` / `RunDenoteCorrect`（凍結済み）は主張も証明も変えずに通った**。評価器と翻訳がどちらも `putsO`・`interpO`・`arraySendO`・
   `hashSendO`・`evalSend` を呼ぶので、これらの中身を変えても一致の証明に影響しない。振る舞いが変わるのは、これまで対象外を返していた場合だけ

## 外したもの（理由）

- `p`・`print`・`pp`（`p` は引数を返すので `Expr` に新しい形が要る。今回は `puts x.inspect` で代わりになる）
- 値オブジェクト・Proc を要素に持つ配列・Hash の表示（CRuby はアドレスを含む `#<C:0x...>` を出す）
- ASCII でない文字を含む String の `inspect`（段階20 と同じく、CRuby ではロケールで変わる）
- Hash の `each_with_index`（`[[k, v], i]` を渡すので、ブロックの引数の分解 `|(k, v), i|` が要る）

## 目標プログラムと定理（`ShowExamples.lean`）

`tests/programs/show_table.rb`: 掛け算の表を作る `row(i, n)`・`table(n)`、配列の表示 `show(xs)`（`xs.to_s`）、
配列を `puts` で出して要素の数を返す `dump(xs)`。

- `show_ints_call`: 整数の配列なら `intsShow xs`（`[x1, x2]`）を返し、状態を変えない
- `show_rows_call`: 整数の配列を並べた配列（行の配列。行の番地は外側と違うこと）なら `rowsShow rs`（`[[...], [...]]`）を返し、状態を変えない
- `dump_ints_call`・`dump_rows_call`: 入れ子を平らにして整数を1つ1行で出し（`rowsLines`）、要素の数を返す
- `show_table_rb_program`: ファイル全体の出力（両モード。`decide +kernel`）

補題は `ShowLemmas.lean`（整数の配列と行の配列の `inspectV?`・`putsLinesV?`、ヒープの大きさから入れ子の深さの上限が足りることを示す `inspectTop_rows` など）。

## Spinel との差（reports/ に下書き。未提出）

- `reports/2026-12-01-puts-recursive-array.md`: 自分を含む配列の `puts` で1段深く出す

ほかの挙動（入れ子の配列・Hash の `to_s`・`puts`、`nil` を含む配列の `puts`、String のエスケープ、Float の `Infinity`・`NaN`・`-0.0`・指数表記、
自分を含む配列・Hash の `to_s`）は CRuby と Spinel で一致した。

## 差分テスト

- ランダム差分テスト（`harness/fuzz_gen.rb`）: 段階18 の文の後に3割くらい、`puts(aN)` と `puts(([aN, [e], hN]).to_s)` を足す。
  2026-12-01 にシード 21・22 の 400 本（`([aN, [e], hN]).to_s` を含むものはシード 21 だけで 23 本）で、段階21 による不一致なし。
  シード 22 の 45 本目の `spinel-differs`（nil に `%` を送ったとき CRuby は NoMethodError、Spinel は TypeError）は段階21 の行を含まない別の件で、未分類のまま次の段階に回す
