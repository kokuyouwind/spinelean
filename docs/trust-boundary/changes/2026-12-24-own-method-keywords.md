# キーワード引数を受け取らない自作のメソッドに渡すキーワードの書き換え（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-own-method-keywords.md](../../decisions/2026-12-24-own-method-keywords.md)。

## 補題と定理

`lean/SpinelSem/Specs/MeterUpdate.lean`（`tests/programs/meter_update.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `advance_meter`: `advance(target, n)`（本体は `target.update(step: n)`）は、target が `Meter` なら `@total` を n だけ増やし、増やした後の値を返す。
  Spinel モードでは、足した値が int64 に収まること。
- `advance_hash`: target が Hash なら、`:step` を n にして target を返す。each の途中でなく、キーが数（NaN を除く）・文字列・Symbol などであること。
- `step_lookup`: その Hash を引くと、`:step` は n、ほかのキーは元のまま。
- `update_run`: `Meter#update` の値と、書き換える場所。
- `program_output`: ファイル全体の出力。

定理が述べているのは、書き換えた後の `target.update({step: n})` について。元の `target.update(step: n)` と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、キーワード引数を受け取らない自作のメソッドに渡すキーワード、`C.new(**h)`、`Hash.new(x, **opts)`、
Data の `x.class.new(k: v)` に広がった。

## 信頼する基盤

`harness/source_rewrite_builtin_keywords.rb` の次の判定が、Ruby ソースから意味論の AST への変換に加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- 同じ名前の `def` が、どれもキーワード引数を受け取らないこと（`plain_names`）
- 同じ名前の組み込みのメソッドが、キーワードを最後の引数の Hash として受け取ること（`own_target?`。例外の表は `TAKING`・`KEYWORDED` と `Set#merge`）
- `Hash.new` のキーワードの検査を写した関数 `__sr_capacity`
