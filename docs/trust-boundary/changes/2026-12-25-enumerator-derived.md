# Enumerator から作った Enumerator を続きから進める（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-enumerator-derived.md](../../decisions/2026-12-25-enumerator-derived.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`Enumerator.new` から `with_index`・`each_slice`・`each_cons`・`cycle` で作った Enumerator の `next` などを、書き換えて読めるようになった。

## 信頼する基盤

- `harness/source_rewrite_cursors.rb`: 番号を付ける・まとめるオブジェクトが、CRuby の with_index・each_slice・each_cons・cycle と同じ順に、同じ値を渡すこと

確かめているのは `harness/generator_check.rb --kind cursor`（`make check` の `generator-check`）と `harness/source_rewrite_check.rb`。
