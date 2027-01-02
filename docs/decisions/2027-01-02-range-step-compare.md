# 2027-01-02: 自作の値の Range#step が `<=>` を呼ぶ回数を CRuby に合わせる

- 見つけ方: `harness/rewrite_mix_check.rb --seed 94`（`<=>` に出力を足したプログラム）。main に前からある違い
- 症状: `(V.new(1)..V.new(4)).step(2)` が `<=>` を呼ぶ回数が、CRuby より1回少なかった
- 原因: CRuby の `range_step` は、向きを決めるために始まりと終わりを比べ、幅の向きを比べ、繰り返しの最初にもう一度始まりと終わりを比べる。
  `harness/library_sources/range_values.rb` は、最後の比較を最初の結果で済ませていた
- 直し: 繰り返しの最初でも比べる
- 検査: `tests/programs/range_step_compare_count.rb` と、上の種94。Spinel も1回少ない（報告候補の下書きに足した）
- 範囲: 読めるプログラムは増えない。意味論と定理は変えていない
