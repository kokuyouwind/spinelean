# Ruby が自動で呼ぶ名前のメソッドを持つクラス（2026-12-29）

docs/decisions/2026-12-29-implicit-names.md

## 補題と定理

`tests/programs/greeting_name.rb`（`Specs/GreetingName.lean`）:

| 定理 | 内容 |
| --- | --- |
| **`program_output`** | ファイル全体の出力（CRuby モードと Spinel モードで同じ） |
| **`greet_str`** | `who` が String なら、`greet(who)` は `"Hello, " + who` |
| **`greet_name`** | `who` が `to_str` を持つ `Name` のオブジェクトなら、`greet(who)` は `to_str` の返した String をつなぐ |

`DenoteProof.lean` に、`implicitO` と、それが使う 20 個の関数について、本体の実行が追いつけば結果も同じになること（`Fol`・`implicitO_fol`・
`implicitO_congr`）を足した。`denote_correct` などの証明が使う。

## 主張の変更

変えていない。

## 意味論の範囲

- `implicitO`（`%im`）: 値に `to_str`・`to_ary`・`to_int`・`to_hash`・`to_proc`・`to_path`・`coerce` などを尋ね、変換した値で元の呼び出しをする
- `ClassMember.implicitOk`: 印 `%implicit` のあるクラスには、`reservedMethodNames`（`class`・`equal?` を除く）と演算子を定義できる
- 対象外で止めるもの: 引数を変換するあいだに受け手が変わる形、自作の変換を持つ値を、表にない組み込みのメソッドに渡す形、
  要素に自作の変換を持つ配列を、要素を比べるか足すメソッドに渡す形
- `1.pow(-1, x)` は、`x` の型を調べる前に RangeError にする
- 変換の失敗の文に出るクラス名が `Enumerator` のときは対象外で止める（CRuby は `Enumerator::Lazy` などを区別する）

## 信頼する基盤

- `harness/ast_implicit.rb`: 組み込みが値に尋ねうる呼び出しを、もれなく `%im` で包むこと。包まない呼び出し（`ALONE`・`QUIET` など）は、
  値に何も尋ねないこと
- `Eval.lean` の `implicitTable`（組み込みのメソッドごとの、変換する引数と順）・`implicitKeeps`・`implicitInert`・`implicitEqual` が CRuby と
  合うこと。`implicit-table-check` が総当たりで、`implicit-name-check` が乱数で確かめる
- `harness/source_rewrite_native_super.rb`: `method_missing`・`respond_to?` などの中の `super` を、組み込みの答えにすること
