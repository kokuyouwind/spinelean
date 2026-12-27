# `merge`・`update`・`merge!` のブロックが Hash を書き換える形（2026-12-27）

## 困りごと

ブロックつきの `merge` は `__sr_merge_all` に書き下して読む（docs/decisions/2026-12-24-helper-methods.md）。ブロックが受け手を書き換えうるプログラム、
`hash`・`eql?` を定義したファイル、`equal?` のあるファイル、トップレベルに `update` などの def があるファイルは、まとめて読めないことにしていた。
Hash の `each` の途中の `clear`・`shift`・`update` なども、意味論の対象外だった。

## 決めたこと

- **ブロックの間は `each` の途中**: CRuby と Spinel は、ブロックを呼ぶ間、受け手に新しいキーを足させない（RuntimeError）。書き下した関数も、受け手の
  `each` の中でブロックを呼ぶ。戻ったとき、キーが消えていれば値を入れない
- **`each` の途中の書き換えを意味論に入れる**: `clear`・`shift`・`compact!`・`select!` の仲間は、ふだんと同じに消す。`update` は、あるキーの値を順に入れ替え、
  新しいキーで RuntimeError（`hashMergeHeld`）。`rehash` と、別の Hash での `replace` は RuntimeError。凍結していれば FrozenError が先
- **渡すキー**: いつも、表にあるほうのキーをブロックに渡す。`eql?` で同じでも、別のオブジェクトなら、比べ方に入らない中身や、書き換えた後の表が違う
- **`hash`・`eql?`**: ファイルの定義が、何度呼んでも値のほかに何も見せない形（`quiet?`。変数・リテラル・比べる演算だけで、読む変数は `initialize` でしか
  変わらない）なら読む。書き下すと、`hash` と `eql?` を呼ぶ回数が変わるため
- **トップレベルの def**: `def update` は private なメソッドになり、受け手のある `h.update` では Hash のメソッドが先に見つかる。同じ名前でも読む（`merge_named?`）
- **`transform_keys!`**: CRuby も Spinel も、ブロックが受け手を凍結しても、いまのキーを消してから FrozenError にする（`dropKeyO`）。
  キーの探し方はふつうの `delete` と同じで、書き換えた Array のキーは見つからずに残る
- **`select!`・`reject!` などのブロックが受け手を凍結する形**: CRuby は消す前に FrozenError、Spinel は始めにしか調べないので消す（`hashKeepPost`）。
  何も消さなければ、どちらも `select!` は nil
- **ブロックがキーの中身を変える形**: 書き下した関数が、ブロックの前にそのキーだけの表を作り、ブロックの後でキーを引けなければ対象外で止める（入れ子の中や Struct の中身の変化も見つかる）。CRuby と Spinel は、
  覚えたハッシュ値で同じ組に値を入れる

## 直した誤り

- `h.update(o) { h[:z] = 5; 3 }` のように、ブロックが受け手に新しいキーを足すと、RuntimeError でなく値を返していた
- `h.update({ a: 2 }, h)` のように引数が受け手自身のとき、足す前の中身を読んで値を戻していた。自分に足しても変わらないので除く（`dropSelfArgs`）
- `h.select! { h.freeze; true }` が nil でなく受け手を返していた
- `h.transform_keys! { h.freeze; … }` で、消えるはずのキーが残っていた
- 開いた String・Integer・Float のブロックを呼ぶメソッドと、同じ名前で `&b` を受け取るクラスが両方あるファイルで、String などの受け手の呼び出しが
  NoMethodError になっていた（`harness/ast_block_pass.rb` の `dual_block`）。main に前からあった誤りで、`make rewrite-mix-check` が見つけた
- `def self.===` のあるファイルで、`alias` で `any?` などの名前をつけたクラスの `o.any?(C)` を、組み込みの `any?` として書き換えていた
  （`harness/source_rewrite_case_eq.rb`）。これも同じ検査が見つけた。def で書いたときと同じく、読まない

## 対象外のまま

- 受け手を凍結したブロックが、前と同じ値を返す形。CRuby は値が変わらないので例外にせず、Spinel は FrozenError。書き下した関数はモードを見分けられない。
  読む側で分けるには、意味論に専用の変換が要り、使うプログラムは見つかっていない
- `hash`・`eql?` が出力する・表を書き換える・例外を投げる形、後から変わる変数を読む形（Spinel のテスト5本）。CRuby と Spinel が `hash` と `eql?` を呼ぶ
  回数と順をそのまま写すには、表の並び（衝突したときに比べる順）まで意味論に入れることになる
- `each` の途中で、凍結した Hash を `rehash` する形（CRuby は RuntimeError、Spinel は FrozenError）。`each` の途中で凍結すると、回っている `each` の数が
  戻らないので、`each` が終わった後の `rehash` も対象外で止まる。写しを取れば数は0から始まり、ほかの値は変わらない
- ブロックの中の `Fiber.yield`、`to_hash` が受け手を凍結する形、`Hash#to_proc` を `&` で渡す形、`compare_by_identity` と `equal?` が両方あるファイル

## 確かめ方

- `make object-identity-check` の merges: `merge` の仲間・`each`・`transform_keys!` などのブロックで、受け手と引数の Hash を書き換える
- `make helper-check`: 書き下しの前後を CRuby で比べる。ブロックが受け手を書き換える形を足した
- tests/programs/hash_merge_block_mutation.rb・hash_merge_block_key.rb・hash_select_bang_frozen_midway.rb・opened_string_block_dual.rb
