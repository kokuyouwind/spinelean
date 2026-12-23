# クラスの値・equal?・ブロックつきの Array.new（2026-12-22）

ユーザーの方針（対応範囲を広げる作業は4並列で進める。2026-12-22。「実装範囲はおすすめで進めてよい」2026-12-02）に沿って、
`docs/coverage/features.md` の「未」と、`make coverage` の「読めない」の理由の多いものから選んだ。基準は CRuby 4.0.4 と Spinel 3e1072e301。

## 調べたこと

Spinel のテスト 16921 本のうち 13720 本が「読めない」になる。理由のうち組み込みのメソッドでは `class`（661 本）が最も多く、`equal?`（208 本）、
`Array.new` のブロック（153 本）が続く。どれも、ほかに読めない書き方のない本数が多い（`class` は 332 本）。

これまで `x.class` は式展開の中だけで読み、`is_a?` の並びで名前の String にしていた。例外や Enumerator のクラスはわからず、
クラスを値として配列に入れたり `==` で比べたりもできなかった。

## 決めたこと

### クラスの値

- クラスは Encoding と同じ値オブジェクト `.obj "Class" [("@name", 名前)]` で表す（`classVal`）。クラスは名前ごとに1つなので、
  `==` も `equal?` も値の等しさで決まる。`Value` に構成子を足すと、値で場合を分ける証明がみな変わるのでやめた
- `x.class` と、値として書いたクラスの定数（`Integer`・このファイルのクラス）は、内部のメソッド `nil.%conv("%class", x)`・
  `nil.%conv("%class_const", 名前)` に読む。式展開の中の `x.class` も同じ読み方に変えた
- 呼べるメソッドは `name`・`to_s`・`inspect`・`===`・`==`・`!=`・`equal?`・`class`。`x.class.new`・`<`・`ancestors`・`raise klass` は意味論の対象外
- `x.instance_of?(C)` は `x.class == C` に読む。`instance_of?` を定義したクラスのあるプログラムでは、ふつうの呼び出しに読む
- クラスの名前は、本体の定数があればそちらを先に探す（`class D; C = String` の中の `C` は String）
- `grep(Integer)`・`all?(String)` など、`===` を使う組み込みにクラスを渡せる
- モジュール（`Comparable` など）は値にしない（`Comparable.class` は Module で、クラスの値と違う）
- このファイルのクラスの定数は、定義が必ず済んでいるところでだけ読む（前に動けば CRuby は NameError。`K = C` は `C` の定義の後だけ）。クラスの関数で `self.name`・`self.===`
  などを定義し直したプログラムでは、クラスの値を読まない
- Lazy や chunk の Enumerator のように、意味論の表し方がそのまま Ruby のクラスにならないものの `class` は意味論の対象外（`valueClass?`）

- 同じ日に main に入った例外の `cause` の変更（2026-12-22-exception-cause.md）も `x.class` の値を足していた。表し方は同じなので `classVal`・
  `classValOf?`・`classSend` は共通にし、読み方は Enumerator とクラスの定数も扱うこちらに揃えた

- 名前の探し方は Ruby に合わせ、読み違えるものは読まない: include したモジュールが同じ名前の定数を持つときと、本体の定数の式が、同じ本体で
  あとから代入する定数の名前を読むとき（Ruby はモジュールの定数・外側の定数を読む）

### equal?

`nil.%conv("%same", x, y)` に読む。`sameObj?` が真偽を決め、決まらないものは意味論の対象外にする。

| 組 | 値 |
| --- | --- |
| nil・true・false・Symbol・62 ビットに収まる Integer・絶対値が 2^-200〜2^200 の Float と 0.0・クラス | 値が同じなら真 |
| ヒープのオブジェクトで番地が同じ | 真 |
| 番地が違う Array・Hash・String・Set・StringIO・ユーザーのクラスのオブジェクト | 偽 |
| 値が違う | 偽 |
| 中身が同じ、書き換えない String・Range・値オブジェクト・大きい Integer、クラスとメッセージが同じ例外、番地が違う Proc など | 意味論の対象外 |

最後の行は、意味論が「同じもの」と「中身が同じ別のもの」を区別しない値。推測で真や偽にしない。

### そのほか

- `Array.new(n) { |i| ... }` は `(0...n).map { |i| ... }` に読む。`n` が負なら ArgumentError、Integer でなければ意味論の対象外（`%array_size`）
- `tally(h)` は `h` に数を足して `h` を返す。値が Integer でなければ意味論の対象外
- Range のリテラルしか代入されない変数の `r % s` を、リテラルの `(1..10) % 3` と同じく Range の `step` に読む
- 引数なしの `print` は `$_` を出す。`$_` を書くのは StringIO の `gets` などだけなので、`stringio` を require しないプログラムでは何も出さない

### 意味論の誤りの修正

- `Time.at(0).utc.respond_to?(:year)`・`Mutex.new.respond_to?(:lock)` が false になっていた（CRuby は true）。`objIntrospect` は組み込みの
  メソッドの一覧を見ないので、Time・Class・Encoding・Mutex・Queue の `respond_to?` は意味論の対象外にした
- 書き換えできる String の `s.to_str` が中身の同じ別の String を返していた（CRuby は自分）。`to_s` と同じく自分を返す。
  自分を返すはずのメソッド 150 個ほどに `y.equal?(x)` を呼んで CRuby と比べて見つけた

- `1 + nil`・`1 < nil` などのメッセージが `NilClass can't be coerced into Integer` になっていた（CRuby は `nil can't be ...`）。CRuby の
  `rb_cmperr`・`coerce_failed` と同じく、nil・true・false・Symbol・Float は `inspect`、ほかはクラスの名前にした
- Enumerator どうしの `+` は、NoMethodError ではなく意味論の対象外にした（CRuby は Enumerator::Chain を返す）

最後の2つは、クラスの値を足して読めるようになった Spinel のテスト（float_elem_binary_nil.rb・iow_float_nil_rhs.rb・
enumerable_chain_enumerator.rb）の不一致で見つけた。

## 試してやめたこと

- `r % s` を意味論の二項演算（`binopD`）の側で Range の `step` に送る案。`binopM_range` など既存の補題の主張が変わるので、
  `harness/ast.rb` で左辺が Range だとわかるときだけ読み替えることにした

## 残したもの

- `freeze`・`frozen?`（オブジェクトごとの凍結の印が要る）、`x.class.new`、クラスの比較 `<`
- Hash のキーに Hash を使うこと、`Set#compare_by_identity`
- Spinel は `1.class == 1` のようなクラスとほかの値の `==` や、`"a" + 1.class` をコンパイルのときに断る（reports/2026-12-22-class-value-operand.md）。
  テストプログラムでは使わない

テストプログラム tests/programs/class_values.rb・object_identity.rb・array_new_block.rb・numeric_error_messages.rb・class_value_scope.rb・class_chain.rb（仕様つき）。
