# クラスの仕組みを意味論の表で持つ（1つ目: 表と証明の直し）

docs/decisions/2027-01-01-class-world.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`worldHook?_none`**・`worldHook?_none_of_def`・`worldHook?_none_of_skips`・`worldHook?_none_ivar`・`worldHook?_none_obj` | 表を使わないプログラムの呼び出しでは、`worldHook?` が何もしない（`ClassWorldLemmas.lean`） |
| `worldName_methodKey`・`methodKey_ne` | 上の補題のための、メソッドの表の名前の性質（`ClassWorldLemmas.lean`） |
| **`ClassWorldExample.program_output`** | 継承・`attr_reader`・`super` を使う例のプログラムの、全体の出力（`ClassWorldExample.lean`） |
| `ClassWorldExample.new_open` | 引数が何の整数でも、`Dog.new(n)` は `Dog` のオブジェクトになる |

## 主張の変更

凍結した主張も、ほかの定理の主張も変えていない。`HeapObj` に種類 `world` を足したので、Lean が自動で作る定理（`sizeOf_spec`・`casesOn`・`eq_def`
など）の型は変わった。

## 意味論の範囲

`HeapObj.world`（クラスの表）と、内部の呼び出し `%world(操作, ...)`・`%w:C#m` を足した。`invokeO` の1か所で `worldHook?` が見る。
いまの読み方はこの呼び出しを作らないので、読めるプログラムの結果は変わらない。この部分の差分テストは、読む側をつなぐ変更で足す。

## 信頼する基盤

変えていない。
