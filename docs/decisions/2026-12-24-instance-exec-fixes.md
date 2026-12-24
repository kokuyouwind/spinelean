# instance_exec と Method の値の、CRuby と違った読み方を直す（2026-12-24）

[2026-12-24-instance-exec.md](2026-12-24-instance-exec.md)（PR #515）のレビューで、CRuby と意味論の結果が違う形が見つかった。どれも Spinel のテストには
なかった。読み方と書き換え（証明の外の、信頼する基盤）だけを直し、`Eval.lean` は変えていない。値を正しく決められない形は、対象外で止めるか読まない。

| 形 | 前 | 直した後 |
| --- | --- | --- |
| `[5].each_with_index.each.map(&f)`（f は中身のわからない Proc） | 値を1つだけ渡した | 対象外で止まる |
| `{ a: 1 }.each.map(&f)`（f は引数2つの lambda） | ArgumentError | 対象外で止まる |
| `C.instance_method(:f, :g).bind_call(o)` | 2つ目の引数を捨てて呼んだ | 読まない |
| `o.instance_exec((k = …; 9), &k)` | 代入の前の k を呼んだ | CRuby と同じ |
| クラスの関数の中で作った Proc への `nil.instance_exec(&k)` | self がクラスになった | 対象外で止まる |
| `m.[] { … }` | ブロックが渡らず LocalJumpError | CRuby と同じ |
| `D.new.class.method(:f).call(x)`（関数 f があるのは別のクラスだけ） | 引数を評価してから止まった | 引数の前に止まる |

## 決めたこと

- 値を1つ渡す Enumerator かは、作ったメソッドの名前だけでは決まらない。もとの受け手を変数に置き、Array・Range・Integer・String であることも実行時に確かめる。
  Hash は、lambda に渡る値の数がメソッドの作りで変わるので外した
- 書き換えが置く `K.instance_method(:f).bind_call(…)` は、`instance_method(__sr_own = :f)` と書いて、もとのプログラムの同じ形と区別する。`__sr_` を含む
  プログラムは書き換えないので、もとのプログラムがこの形になることはない
- `%exec` は Proc を引数より先に読む。引数が変数の読み出しかリテラルのときだけ直接使い、ほかは `&k` を最後に読む補助のメソッドを通す
- 意味論では、環境に self がないことと self が nil であることを区別できない。クラスの関数か、クラス・モジュールの本体にブロックがあるプログラムでは、
  nil への `instance_exec` を対象外で止め、main への `instance_exec(&k)` は読まない

## 確かめ方

- `tests/programs/unknown_proc_order.rb`・`class_value_method_object.rb`: CRuby と同じになった形
- `tests/spinelean/` の `unknown_proc_index`・`unknown_proc_hash_lambda`・`instance_exec_nil_self`・`class_method_object_missing`・`instance_method_arguments`:
  止まる形と読まない形
- 関係する Spinel のテスト 6,321 本で、分類が変わったものはない
