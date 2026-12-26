# ブロックなしの map などの書き換えで、読めなくなっていた形を戻す（2026-12-27）

## 決めたこと

[2026-12-25-stored-enumerators.md](2026-12-25-stored-enumerators.md) の書き換え `StoredEnumPass` が入ってから、前は出力が一致していた
Spinel のテストのうち3本が、意味論の対象外で止まっていた。`Eval.lean` を変えずに、読む側だけを直す。

| テスト | 原因 | 直し方 |
| --- | --- | --- |
| `builtins_find` | 2つの def がどちらも `&b` を受け取ると、b にいつも Proc が入ることを確かめられず、`xs.find(&b)` まで書き換えていた | 変数を def ごとに分けて調べる |
| `srange_step_enum_size` | 書き換えが足した def の引数 `r` のせいで、元のファイルの `r % 2` の r が Range だとわからなくなっていた | `harness/ast.rb` も、変数を def ごとに分けて調べる |
| `to_enum_stored_map_select` | `h.each(&:odd?)` のあるファイルでは代わりのクラスに `each` を定義しないのに、`each` しか呼ばない Enumerator まで置き換えていた | そのときは置き換えない |

Ruby のローカル変数は def の外と共有しないので、def ごとに分けても、値を入れる場所を見落とさない。

## 読まないまま残した形

`local_named_sb_shim_collision` は直していない。書き換えできる String の `sub!` に、凍結した String をパターンとして渡し、ブロックも渡す形で、
Spinel モードだけが対象外で止まる。2026-12-25 から、Spinel モードではリテラルを凍結した String に読むことがある。意味論の `strLock` は、
書き換えできる String にしか「読んでいる途中」の印をつけず、凍結したパターンを「ブロックが書き換えた」と見なす。直すには `Eval.lean` を
変える必要がある。
