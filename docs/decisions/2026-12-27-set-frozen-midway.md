# Set を書き換える途中で、受け手が凍結されるか Hash のキーになる形（2026-12-27）

## 困りごと

`s.merge(o, [9])` で、`o` の `each` が最後の要素を渡した後に `s` を凍結すると、CRuby は `9` を足すのに、意味論（CRuby モード）は FrozenError にしていた。
`h[s] = 1` のように `s` を Hash のキーにすると、CRuby と Spinel の `h[s]` は nil なのに、意味論は 1 を返していた。
`o` の後に続く Array・Range・Set の引数だけが、書き換えの前の確認（`setLiveE`）を通っていなかった。
ほかの Set の演算も、途中で凍結されると対象外で止まっていた。

## 決めたこと

- **凍結**: CRuby と Spinel の手順をそのまま書く
  - CRuby の `Set#merge`・`select!`・`map!` などは、始めに1度だけ凍結を調べ、その後は凍結した Set にも書く（`setForceE`。中身を写して書き換え、入れ直してから凍結に戻す）。
    `subtract` と `delete` の仲間は、要素を1つ消すたびに調べる
  - Spinel の set.rb は、`merge` では引数ごとに、足し引きでは呼び出しごとに調べ、FrozenError にする
- **Hash のキー**: 途中で受け手が Hash のキーになった後の書き換えは、どの引数でも対象外で止める（`setKeyedE`）。CRuby と Spinel の Hash は、足したときの
  ハッシュ値を覚える。書き換えた後に `h[s]` で見つかるかは、覚えた値と、`rehash` や表の大きさの変化で決まる。意味論の Hash は、Set のキーのハッシュ値を
  覚えていない。覚えるには Hash の表の形を変え、キーを探す補題を全部書き直すことになる。この形は Spinel のテストに1本もないので、見合わない

## 確かめ方

- tests/programs/set_frozen_midway.rb（CRuby と Spinel は違う値になり、意味論はそれぞれのモードで同じ値を出す）
- `make object-identity-check` の sets に、`merge` の続きの引数と、最後の要素を渡した後に凍結する・キーにする形を足した。直す前の意味論では6件落ちる。
  前の検査は `merge` に引数を1つしか渡さなかったので、この誤りを見つけられなかった
