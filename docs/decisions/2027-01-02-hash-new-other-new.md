# 2027-01-02: ほかのクラスの new があっても、Hash.new に渡す lambda の引数の数を確かめる

- 見つけ方: `harness/rewrite_mix_check.rb --seed 91`。main に前からある違い
- 症状: `class Enumerator; def self.new … end` のような定義があるファイルで、`Hash.new(&lambda { |a| a })` が TypeError にならなかった
- 原因: `harness/source_rewrite_proc_values.rb` は、ファイルのどこかに `new` という名前の定義があれば、`Hash.new` も置き換えられたとみて、
  引数の数の確認を飛ばしていた
- 直し: `Hash.new` を置き換えうる `new` だけを数える（`own_hash_new?`）。名前のわかるクラスの `new` は、Hash・Object・BasicObject・Class・Module のもので
  なければ数えない。モジュールのメソッドの `new`（`Hash.extend(M)` で入る）、トップレベルの `new`、場所のわからない `new` は、これまでどおり数える
  `Hash` という名前を別のクラスが持ちうるファイル（`Hash = Other`、`const_set`、自作の `class Hash`）では、どの `new` も数える。別名は `M::Other = Hash` や
  多重代入も見る（レビューの指摘）
- 検査: `tests/programs/hash_new_lambda_arity_other_new.rb`・`tests/programs/hash_new_other_hash_constant.rb`・
  `tests/class_world/hash_new_through_alias.rb` と、上の種91。Spinel は引数の数を確かめない（前に見つけたバグと同じもの）
- 範囲: 読めるプログラムは増えない。意味論と定理は変えていない
