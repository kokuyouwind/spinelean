# 安全参照 `&.` と `for` ループ

docs/decisions/2026-12-07-safe-nav-for.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.ForLoop.range_sum_for_call`** | `for i in a..b; s += i; end; s` は `rangeSum a b` を返し、状態を変えない（Spinel モードでは a ≥ 0 で和が int64 に収まる前提）。`upto` 版・`each` 版と同じ値。ループの変数 `i` が外の変数として残ることも不変条件に入れた（`tests/programs/for_loop.rb`） |
| **`Specs.SafeNav.len_or_nil_nil_call`**・**`len_or_nil_str_call`** | `s&.length` は、s が nil なら nil（`length` を呼ばない）、String なら文字の数（`tests/programs/safe_nav.rb`） |
| `Specs.SafeNav.isAVH_nil_nilClass`・`isAVH_str_nilClass` | `&.` の判定 `is_a?(NilClass)` は nil だけを真にする |

## 主張の変更

変えていない（凍結した主張も、既存の補題も）。

## 意味論の範囲

変えていない（`Eval.lean` は無変更）。テストプログラム `safe_nav.rb`・`for_loop.rb` は CRuby・Spinel・意味論で一致する。
`spinel_bug_for_empty_array_literal.rb`（空の配列リテラルを回す for の値で C のコンパイルが失敗する。T6）と
`spinel_bug_for_user_each_value.rb`（ユーザー定義の each を回す for の値が配列になる。T31）は Spinel のバグの回帰用。

## 信頼する基盤

`harness/ast.rb` に読み替えを2つ足した。

- `r&.m(args)` → `(%snK = r).is_a?(NilClass) ? nil : %snK.m(args)`（`safe_nav_call`）。呼び出しは `&.` のない形と同じ関数で読み、
  レシーバの式だけを変数に置き換える。読んだ形のレシーバがその変数でないもの（定数のレシーバ、`chunk` などレシーバの形を見て読む呼び出し）は
  読まない。複合代入の `&.` は今までどおり読まない
- `for x in c; body; end` → `c.each { |%for| x = %for; body }`（`for_node`）。ブロックの中だけの変数は `%for` だけなので、x と
  本体の変数は外に残る。`for a, b in c` は `|%for0, %for1|`。ループの変数がローカル変数でないもの・`*`・入れ子の分解は読まない
