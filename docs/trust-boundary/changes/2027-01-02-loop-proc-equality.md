# くり返しの中で作った Proc の `==` と、Hash の端の `clamp`（2027-01-02）

決定の記録は [docs/decisions/2027-01-02-loop-proc-equality.md](../../decisions/2027-01-02-loop-proc-equality.md)。

## 補題と定理

`Eval.lean` に2つ、`ProcTwinLemmas.lean` に4つ。`eqH_` の2つは、Proc を開き直して Comparable を入れていないことを前提にする。

| 定理 | 内容 |
| --- | --- |
| `procCaps_nil`・`procCaps_cons` | 印でない変数は、どのモードでもとらえる |
| `procCaps_spinel` | Spinel のモードでは、印の変数をとらえない |
| `eqH_proc_twin` | `procTwin` の Proc どうしの `==` は true |
| `eqH_proc_ne` | `procTwin` でない、番地の違う Proc の `==` は false（Proc の写しを作っていないとき） |
| `procTwin_of_cells_ne` | 印のセルが違えば（別の呼び出しで作ったものなら）`procTwin` ではない |

## 主張の変更

弱めたものはない。補助の補題 `denote_procLit` の右辺は、とらえる変数が `procCaps c.mode cs` になった（評価器の定義に合わせた）。

## 意味論の範囲

- CRuby のモードで、同じ場所を同じ環境で2回動かして作った Proc は、`==` と `eql?` で等しい
- `clamp` の下の端が Hash で、上の端が違う種類の組み込みの値なら ArgumentError。Rational と Complex の端の組は対象外

## 信頼する基盤

`harness/repeated_procs.rb` が増えた。くり返しの中の `proc { }` を見つけて、とらえる変数を1つ足す。見落とすと、CRuby では等しい Proc を
等しくないとする。`harness/proc_equality_check.rb` が CRuby と比べる。
