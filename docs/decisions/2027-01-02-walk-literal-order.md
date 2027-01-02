# 2027-01-02: かっこで囲んだ配列の min・max を、Range#each の書き換えで包まない

- 見つけ方: `harness/rewrite_mix_check.rb --seed 71`（PR #666 のマージ前）。PR #666 より前からある違い
- 症状: `Range#each` を定義し直したファイルで、自作の `<=>` を持つ値の `([x, y]).max`・`([x, y]).min` が、`<=>` を CRuby と逆の順に呼んだ
- 原因: CRuby は `[x, y].max` と直接書いた形では配列を作らずに比べ、`x <=> いまの最大` の向きに呼ぶ。かっこで囲んでも同じ。
  `harness/source_rewrite_range_walk.rb` は、Range かもしれない受け手を `__sr_walk_ends(...)` で包む。配列のリテラルは包まないが、
  かっこで囲んだものは、包まなくてよいと見分けていなかった。包むと、変数に入れた配列の順になる
- 直し: 受け手が Range でないとわかるかを見るとき（`never?`）、式が1つのかっこを外す
- 検査: `tests/programs/range_own_each_literal_max.rb`（CRuby・Spinel・意味論で一致）と、上の種71
- 範囲: 読めるプログラムは増えない。意味論と定理は変えていない
