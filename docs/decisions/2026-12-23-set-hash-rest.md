# Set と Hash の残り: `compare_by_identity`、Hash をキーにする Hash、Set の `freeze`（2026-12-23）

`docs/coverage/features.md` で Set と Hash に残っていた `Set#compare_by_identity` と、Hash をキーにする `Hash#store`、
[freeze](2026-12-22-freeze.md) で入れなかった Set の `freeze`・`frozen?` を意味論に入れた。基準は CRuby 4.0.4。

## 要素を同一性で比べる Set

Set の本体（`setMethods`）は、要素の表 `@h`（Hash）のメソッドを呼ぶ式で書いてある。`compare_by_identity` を呼んだ Set の `@h` は、Hash の
代わりに `HeapObj.idHash`（要素を挿入した順に並べたもの）を指す。`idHashSendO` が同じ名前のメソッドを同一性で答えるので、Set の本体は
ほとんどそのまま使える。`hashGet` は `idHash` に none を返すので、値で比べる Hash の操作に渡しても、違う答えにはならず意味論の対象外で止まる。

同じオブジェクトかは `equal?` と同じ `sameObj?`・`frozenStrTie` で決める。意味論の値から決まらない組（書き換えのない String `.str` どうし、
2^62 以上の Integer など）に当たったら意味論の対象外にする。決まる組を増やすために、`harness/ast.rb` は、`compare_by_identity` を書いた
プログラムで次の2つを行う。どちらも前からある仕組みで、使う条件を広げただけ。

- 計算した文字列を、書き換えるメソッドがなくても、番地を持つ String にする（`harness/fresh_strings.rb`）
- クラスに見えない書き込みメソッド `%frozen` を足し、オブジェクトをヒープに置く

CRuby 4.0.4 の出力で確かめて合わせたところ:

- `|`・`+`・`-`・`^`・`dup` の結果は、自分と同じ比べ方（`setLikeE`）。`&`・`Set.new(s)`・`flatten`・`classify`・`divide` と `map!` の後は、ふつうの Set
- `replace` は、引数が Set なら引数の比べ方に合わせ、Array などなら変えない
- `==` は、比べ方が違えば、どちらも空のときだけ真。`<=>` は大きさが同じなら部分集合かだけを見るので、比べ方が違っても 0 になる
- `intersect?`・`disjoint?` は、`&` と同じく小さいほうを回す（比べ方が違うと、どちらを回すかで結果が変わる）
- `each` の途中なら RuntimeError。ただし、もう同一性で比べる Set なら、途中でも凍結していても自分を返す

同じ見直しで、`^` に重なる要素のある Array を渡すと CRuby と違う結果になる誤りを直した（`Set[1] ^ [1, 1]` は `Set[]`。CRuby は引数を先に
Set にする）。

`Hash#compare_by_identity` は、Spinel が断る形があるので入れていない（意味論の対象外のまま）。

## Hash をキーにする Hash

Array のキー（[2026-12-20](2026-12-20-array-keys.md)）の `keyForm` を Hash に広げた。`Hash#eql?`・`Hash#hash` は組の順によらないので、組の形を
キーの形の順に並べ替えてから1つの形にする（`hashFormOf`）。既定値は見ない。キーにした後で書き換えた Hash の扱い（もとの中身でも新しい中身でも
見つからない）も Array と同じで、キーにしたときの形をヒープに残して調べる（`akeySnapObj`）。

`keyForm` を使う `uniq`・`tally`・`group_by`・`-`・`&`・`|`・`to_set` と、`merge`・`==`・`eql?` でも、Hash を中身で比べられるようになった。
Hash リテラルのキーには、Hash のほかに、Set・ヒープに置いたオブジェクト・書き換えできる String も書ける。

## Set の `freeze`

Set は `each` の回数 `%iter` をインスタンス変数に持つので、オブジェクトを凍結すると回せなくなる。そこで、Set のオブジェクトではなく、
要素の表 `@h` を凍結する（`freezeSetO`）。Set が凍結しているかは、表が凍結しているかで決まる。

自分を書き換えるメソッドの本体は、最初に `%thawed` を呼ぶ（`setThawE`）。凍結していれば、引数や `each` の途中かを見る前に FrozenError になる
（CRuby の `rb_check_frozen` と同じ順）。本体に調べ忘れがあっても、凍結した表は書き換わらない。

## 入れなかったもの

- Proc・StringIO・Enumerator・例外の `freeze`、`clone`、`Set#hash`
- 同一性で比べる Set を Hash のキーや Set の要素にする形
- 要素やキーに Set・オブジェクトを含む Hash をキーにする形、キーにした後で書き換えた Hash のある表の `rehash`
- ふつうの Set から `compare_by_identity` で移した String を、その複製どうしで比べる形（同じ複製かが意味論の値から決まらない）

## Spinel との差

非公開の Artifact「Spinel バグ報告の下書き」に2件足した（tests/programs/set_spinel_bugs.rb）。

- 要素に Set のない凍結した Set の `flatten!` が FrozenError になる（CRuby は nil）
- 同一性で比べる Set に `map!` を呼ぶプログラムで、その前の `s.to_set` が自分ではなく別の Set になる

同じ文字列リテラルを2回評価すると、Spinel は同じオブジェクト、CRuby は別のオブジェクトになる。意味論はリテラルの同一性を決めない（対象外）。

## 確かめ方

`harness/set_hash_check.rb`（`make check` の `set-hash-check`）が、中身の等しい別々の Array・Hash・String を要素やキーにするランダムな
プログラムで、CRuby・Spinel・意味論を比べる。テストプログラムは tests/programs/set_by_identity.rb・set_freeze.rb・hash_key_hash.rb・
hash_key_memo.rb。証明の例は `lean/SpinelSem/Specs/HashKeyMemo.lean`（座標の Hash をキーにした覚え書きが、座標から値への表として働く）。
