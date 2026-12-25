# モジュールを値として使う形を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-module-values.md](../../decisions/2026-12-25-module-values.md)。

## 補題と定理

`lean/SpinelSem/ClassFunctionLemmas.lean`。

- `class_function_call`: 変数に入れたクラス `C` の `k.f(args)` は、クラスの関数 `C.f(args)` の呼び出しになる
- `objIntrospect_class`: 上の証明に使う、メソッド表の引き方

`lean/SpinelSem/Specs/SwappedCodec.lean`（`tests/programs/swapped_codec.rb`）。公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

- `program_output`: 全体の出力
- `encode_call`・`decode_call`: 変数に入れたモジュールへの呼び出しは、そのモジュールの関数を呼ぶ
- `round_trip_call`: `round_trip(codec, n, key)` は、2つのモジュールのどちらを渡しても `n` を返し、ほかは何も変えない。
  前提は、`Class` という名前の Struct を作っていないことと、Spinel モードでは `n` と `encode` の結果が int64 に収まること

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。include・extend・prepend に使わないモジュールと、`Comparable`・`Enumerable`・`Kernel` を、値として使えるようになった。
例外クラスでないクラスの値を使うファイルの `raise k, msg` は、k を先に確かめる形か、読まない形になった。

## 信頼する基盤

- `harness/source_rewrite_module_values.rb`: モジュールとクラスの違いが見えうる所を、文面から全部拾うこと
- `harness/source_rewrite_raised_values.rb`: ファイルに出てくる、例外クラスでないクラスの名前を全部拾うこと
- `harness/ast.rb`: `Comparable__sr_v`・`Enumerable__sr_v`・`Kernel__sr_v`・`Module__sr_v` を、その名前のクラスの値に読むこと

確かめているのは `harness/module_value_check.rb`（`make check` の `module-value-check`）と `source-rewrite-check`。
