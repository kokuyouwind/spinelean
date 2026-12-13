# Proc の合成・curry と、call の別名・lambda?・arity・parameters（2026-12-13）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md の Proc（25.0%）を広げる。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 数えられなかった理由: 計測の限界

`<<`・`>>`・`curry`・`to_proc` は Proc を返す。harness/feature_coverage.rb の試し書きは `p(戻り値)` だけだったので、
出力が `#<Proc:0x…>`（アドレス）になり、「毎回同じ結果になる書き方を作れなかった」として捨てていた。
試し書きの値が Proc なら、`p((式).call(1))` に書き直して、呼んだ値を比べるようにした。
あわせて Proc の受け手を `proc { |v| v + 1 }`、同じ種類の引数を `proc { |v| v * 2 }` にした（どちらも恒等の Proc だと、
合成の順の誤りが出力に出ない）。

## 足すもの（`procSendO`）

| メソッド | 値 | CRuby 4.0.4（proc.c） |
| --- | --- | --- |
| `[]`・`===`・`yield` | `call` と同じ | `proc_call` の別名 |
| `to_proc` | 自分 | `proc_to_proc` |
| `eql?` | `==` と同じ（意味論では同じ番地の Proc だけ等しい） | `proc_eq` |
| `lambda?` | lambda か（合成・curry の Proc は作ったときに決めた値） | `rb_proc_lambda_p` |
| `arity` | 引数の数（`proc { }` で作った Proc の引数はどれも必須の引数）。合成・curry の Proc は -1 | `proc_arity` |
| `parameters` | lambda なら `[[:req, :x], …]`、proc なら `[[:opt, :x], …]`。合成・curry の Proc は `[[:rest]]` | `rb_proc_parameters` |
| `f << g`・`f >> g` | 先に呼ぶ Proc（`<<` なら g、`>>` なら f）に引数をそのまま渡し、その値1つで後の Proc を呼ぶ Proc。lambda かどうかは先に呼ぶ Proc と同じ。引数は Proc だけ（`call` を持つほかのオブジェクトは意味論の対象外） | `rb_proc_compose_to_left`・`_to_right`・`compose` |
| `curry`・`curry(n)` | 引数を集め、`n` 個（省略したら必須の引数の数。合成・curry の Proc は 0）に届いたらもとの Proc を集めた引数で呼ぶ Proc。lambda で `n` が引数の数と違えば ArgumentError。合成・curry の Proc の `curry(n)` は意味論の対象外 | `proc_curry`・`make_curry_proc`・`curry` |

合成と curry の Proc は、ヒープの新しい種類 `HeapObj.procComp`・`HeapObj.procCurry` に置く。CRuby ではどちらも C の関数の Proc で、
本体の式を持たない。呼ぶと（`invokeProcO`）、`%p`・`%q`・`%a0`… に値を入れた環境で `%p` などを `procCallName` で呼ぶ式を実行する
（`procBodyO`）。呼び出しの後はローカル変数と `frames` を元に戻す。ふつうのメソッドの呼び出しと同じく、呼ぶたびに fuel を使う。

`inspect`・`to_s` は Spinel がファイルと行を出さず形が違うので、`source_location` は行を持たないので、対象外のまま。
`ruby2_keywords` は Spinel がコンパイルを断る（docs/limitations.md にある意図的な仕様差）ので入れない。

## Spinel との差

固定版の Spinel は、次を CRuby と違う値にする（下書きは非公開の Artifact「Spinel バグ報告の下書き」）。

- 合成の Proc の `parameters` が `[]`（CRuby は `[[:rest]]`）
- `f.curry.curry` をコンパイルできない（unsupported call）

`proc { it }.parameters` も違う（CRuby は `[[:opt]]`、Spinel は `[[:opt, :_1]]`）が、`it` と番号つきの引数は harness/ast.rb が読まない。
