# 標準出力と標準エラー出力を値として読む（2026-12-24）

## 決めたこと

`$stdout`・`STDOUT`・`$stderr`・`STDERR` を値として使う形と、`$stdout`・`$stderr` を差し替える形を読む。`Eval.lean` は変えない。
書き換えは `harness/source_rewrite_streams.rb`（`StreamPass`）、代わりに入れるクラスは `harness/library_sources/stdio.rb`。

- `io.puts`・`print`・`write`・`<<`・`printf`・`putc`・`p` と、`io` をメソッドに渡す・変数や配列に入れる・比べる形
- `$stdout = x`・`$stderr = x`（`StringIO` と、`write` を持つ自作のクラスのオブジェクト）と、その後のレシーバなしの `puts`・`print`・`p`・`putc`
- `warn`・`x.display`・`flush`・`sync`・`fileno`・`is_a?(IO)`・`inspect`
- 差し替えていない `$/`・`$,`・`$;`（同じファイルの `SeparatorPass`）。いつも `"\n"`・nil・nil なので、その値に書き換える

標準出力と標準エラー出力は、代わりのクラス `IO` のオブジェクト2つにする。標準出力のほうが本物の `print` を呼ぶ。

```ruby
$stdout = tee
puts "x"
# ($__sr_out = Port__sr.check(tee, "$stdout"); Port__sr.puts_to($__sr_out, ["x"])) と同じに動く
```

差し替えた先に渡す値は、CRuby 4.0.4 で測ったとおりにする。`puts` は1行を `write(行, "\n")` で渡し、`print` は引数ごとに `write(x)` を呼び、
`p` は `write(x.inspect, "\n")` を呼ぶ。`write` が引数を1つしか取らなければ、行と改行を2回に分ける。

### 標準エラー出力

意味論の結果は、標準出力・終了の種類・例外の3つで、標準エラー出力を持たない。`warn` や `$stderr.puts` は、渡す文字列を作るところまで動かし、
書いた内容は捨てる。だから、定理は標準エラー出力について何も言わない。差分テストも比べない。

### 比べた案

| 案 | 採らなかった理由 |
| --- | --- |
| 意味論の値に IO を足す | `Eval.lean` と既存の証明が変わる。オブジェクトとメソッドの組で足りる |
| `$stdout.puts` を、レシーバなしの `puts` にするだけ | 前からある読み方。変数や引数に入れた形と、差し替えた形が読めない |
| 標準エラー出力も結果に入れる | 結果の型が変わり、すべての定理の主張が変わる |

## 読まないもの

- 外の環境で値が変わるもの: `tty?`・`isatty`・`winsize`・`$$`・`$PROGRAM_NAME` など
- `STDERR.dup`・`reopen`・`close`・`fcntl` など、ファイルの番号を扱うもの。呼ぶところまで動けば、意味論の対象外で止まる
- `IO`・`Object` を開き直して出力のメソッドを足す形、`$_`、`at_exit`、`File::NULL`
- `$/`・`$,`・`$;` への代入

## 結果

- 標準出力や標準エラー出力を値として使う Spinel のテスト 287 本で、CRuby と一致するものが 4 本から 24 本になった。読めないものは 278 本から 252 本。不一致と、一致しなくなったものは 0
- 残りの多くは、`File`・`require`・`Process` など、ほかの理由でも読めない
- `harness/stream_check.rb` で、書き換えの誤りを2つ見つけて直した（引数が1つの `write` への渡し方と、空の行の `puts`）
- Spinel は、差し替えた後の `print`・`p` の渡し方が CRuby と違い、`$stdout = 3` を例外にしない（`tests/programs/output_port_spinel_bugs.rb`）
