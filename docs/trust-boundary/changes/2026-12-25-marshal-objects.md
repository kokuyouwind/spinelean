# ふつうのクラスのオブジェクトの `Marshal`（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-marshal-objects.md](../../decisions/2026-12-25-marshal-objects.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。ふつうのクラス・Struct・Data のオブジェクトの `Marshal.dump`・`Marshal.load` と、入れた順が文面から決まらない
`instance_variables` が、読む前の書き換えで動くようになった。

## 信頼する基盤

- `harness/library_sources/marshal.rb` が、CRuby の `Marshal` と同じバイト・値・例外を返すこと
- `harness/source_rewrite_marshal.rb` が作る、クラスごとの関数（名前・作り方・変数の読み書き）が、ファイルのクラスと合うこと
- `harness/source_rewrite_ivar_lists.rb` が、値を入れるところを全部控えること
- `harness/ast.rb` は、書き換えた文面の `__sr_marshal_leaf`・`__sr_marshal_unleaf` を意味論の `Marshal` に読む

検査は `make marshal-object-check`。

自作の `new` のある Struct・Data と、自作の `allocate` のあるクラスの復元は、対象外で止める。
