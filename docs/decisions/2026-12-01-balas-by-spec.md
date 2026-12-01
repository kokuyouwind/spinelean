# 2026-12-01 bin/balas add が重い証明を上限つきで確かめ、--by-spec を案内する（BalasRuby 段階26）

## 背景

`bin/balas add` はファイル全体の出力の定理を、意味論で計算した出力を Lean のカーネルで `decide +kernel` でもう一度計算して証明する。
呼び出しやループの回数が多いとこれが重く、fib.rb の `fib(20)`（約 2 万回の呼び出し）ではカーネルがメモリを使い切る。
段階25 までの `add` は上限なしで `lake build` を走らせるので、

- 機械のメモリを使い切るまで（あるいは何十分も）待たされ、
- 失敗すると `harness/targets.txt`・`FromRuby/<Module>.lean`・`Specs/<Module>.lean`・`lean/Checks.lean` が書き換わったまま残り（`make check` が通らない）、
- 主張だけを作る `output-by-spec` に切り替えるには、手で targets.txt に3列目を足し、Specs を作り直す必要があった。

## 決めたこと

- `add` は Lean で確かめるときに上限をつける。`lake env lean -M <MB>`（Lean のメモリの上限）と `timeout <秒>`。
  既定は 4096 MB・300 秒で、環境変数 `BALAS_LEAN_MEMORY`・`BALAS_LEAN_TIMEOUT` で変えられる。
  既存の 33 対象の `Specs/*.lean` は 4096 MB の上限で全部 10 秒以内に通る（手で書いた仕様の証明を含めて）。fib.rb の `decide` は 4096 MB でも 1024 MB でも
  45 秒ほどで `(kernel) excessive memory consumption detected` で止まる。
- 上限で止まったら（メモリ・時間切れ・`deterministic timeout`・`maximum recursion depth`）、変更をすべて元に戻し、作った定理を `build/balas/<Module>.lean` に残して、
  `--by-spec` と上限の上げ方を案内する。ほかの理由で Lean が通らないときも元に戻す（段階25 までは書き換えたまま残していた）。
  また、意味論で実行して定理を作る（対象外なら止まる）のを、ファイルを書き換える前にした。
- `bin/balas add FILE.rb Module --by-spec` を足した。全体の出力の主張だけを作り、targets.txt の3列目に `output-by-spec` を書く。
  `lean/Checks.lean` には import だけを足し、`#print axioms` は手で定理を書いてから足す（`bin/balas specs --update` が足す）。
  `bin/balas spec ... --by-spec` で書く前に見られる。
- `output-by-spec` を、CRuby モードと Spinel モードで出力が違うプログラムにも使えるようにした（段階25 は両モードで同じものだけ）。
  違えば `ProgramOutputCruby`・`ProgramOutputSpinel`（Spinel モードで対象外なら CRuby モードだけ）を作り、手で `program_output_cruby`・`program_output_spinel` を書く。
  両モードで同じときの生成物（fib.rb の `ProgramOutput`）は段階25 と1文字も変わらない。
- `bin/balas specs` は、`output-by-spec` の対象に手で書く定理がそろっているかと、`lean/Checks.lean` に各対象の import と `#print axioms` があるかも確かめる。
  `--update` は Checks.lean に足りない行を足す（手で書く定理がまだないものの `#print axioms` は足さない）。
- `harness/balas_add_check.rb`（`make check` の `balas-smoke`）: 重すぎるもの（`tests/balas_add/heavy_fib.rb`、時間の上限を 10 秒にして速く止める）で
  変更が元に戻り `--by-spec` を案内すること、`--by-spec`（両モードで違う `tests/balas_add/overflow.rb`）で主張が2つできて specs が知らせること、
  ふつうの add が両モードの定理を証明して `#print axioms` を足すことを確かめ、終わったら（失敗しても）元に戻す。45 秒ほど。

## 変えていないこと

- Lean の定義と定理（主張・証明とも）。凍結した定理も変えていない。
- 信頼する基盤。`bin/balas` は証明の外の道具で、上限は「待つかどうか」を決めるだけ。定理そのものは Lean が確かめる。
  `add` の確かめは `lake env lean` で1ファイルだけを見るので olean は作らない（次の `lake build` が作る）。

## 今回しないこと

- 重さを Lean にかける前に見積もること（評価器の fuel とカーネルの計算量の関係がはっきりしないので、実際に上限つきで試す）。
- `--by-spec` で主張を作ったあと、メソッドの仕様から全体の出力を示す証明のひな形を作ること。
