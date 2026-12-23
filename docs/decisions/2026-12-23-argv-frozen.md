# 引数の文字列の凍結（2026-12-23）

[任意の ARGV を扱う設計](2026-12-23-argv-input-design.md) の手順3。凍結の印は [freeze と frozen?](2026-12-22-freeze.md) のものを使う。

## 実測

CRuby 4.0.4 と固定した Spinel は、どちらも次のとおりに動く。

| 式 | 結果 |
| --- | --- |
| `ARGV.frozen?` | `false` |
| `ARGV[0].frozen?` | `true` |
| `ARGV[0] << "z"` | FrozenError（`can't modify frozen String: "a"`） |
| `ARGV[0].dup.frozen?`・`(+ARGV[0]).frozen?` | `false` |
| `ARGV[0].encoding` | UTF-8（UTF-8 のロケールで起動したとき。ASCII だけの引数も） |

## 決めたこと

- `frozen?` か FrozenError を書いたプログラムでだけ、引数を凍結した String としてヒープに作る。式は、文字列リテラルの `.freeze` と同じ
  `nil.%conv("%freeze", s.%str_new())`。`Eval.lean` は変えない。
- ほかのプログラムでは、これまでどおり文字列の値（`.str`）にする。値のほうが証明が短く、`<<` などの書き換えは意味論の対象外として止まるので、
  誤った答えにはならない。
- どちらにするかは、読んだ AST の中に `%frozen?` か `FrozenError` があるかで決める。差分テスト（`SpinelAst.with_argv`）と証明の生成物
  （`spinel-sem lean-src`）で同じ判定をする。文字列の中に書いてあるだけでも凍結した String になるが、そのほうが実物に近いので害はない。
- `ARGV` から取り出した文字列の `encoding` は UTF-8 と読む。UTF-8 のロケールで起動することは、任意の引数の定理の前提にすでに入っている。
- `rescue => e`（クラスを書かない rescue）だけで FrozenError を受けるプログラムは、値のままなので対象外で止まる。拾うには `FrozenError` と書く。
- 凍結した String にしたプログラムでは、同じ中身の引数も別々のオブジェクトになる。そのため、同じ中身の引数があるときの `ARGV.sort` は、
  書き換えできる String の配列と同じく対象外（どちらが先に並ぶかを意味論が決めない）。`ARGV.uniq.sort` は拾える。

## 実証

`tests/programs/argv_shout.rb`: 引数に `<<` で `!` を足そうとして、FrozenError を受け止めて `+` で作り直す。任意の引数の列で、どちらのモードでも、
`!` を足した行と、変わっていない元の引数の行を順に出すことを証明した（`Specs.ArgvShout.program_output_args`。前提なし）。
