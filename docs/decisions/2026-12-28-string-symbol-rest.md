# String と Symbol の残りのメソッドと引数の形（2026-12-28）

## 困りごと

Spinel のテストのうち 104 本が、String か Symbol のメソッドの、意味論にない形で止まっていた。隣の「正規表現と文字列の検索・置き換え」も 85 本ある。
理由の多くは1〜5本ずつで、次の4つに分かれた。

- **エンコーディング**: `encode`・`force_encoding`・`scrub` の引数と例外、ASCII-8BIT と壊れた UTF-8 の String の `[]=`・`insert`・`slice!`・`succ`・`ljust` など
- **引数の型**: `split(nil)`・`split(:a, 2)`・`index("a", 1.9)`・`lines(1)`・`between?("a", 3)` のような、変換か TypeError・ArgumentError になる形
- **引数の数と位置**: `match?(s, pos)`・`split(sep, limit)`・`byteindex(/re/)`・`upto(e, exclusive)`
- **凍結した String**: FrozenError と引数の例外のどちらが先か

## 決めたこと

- **既にある場合分けの、対象外になる手前に足す**: `strOwnO`・`byteMutO`・`strSendMore` などの式の先頭には条件を足さない。補題の形と、これまでの
  証明をそのまま使える
- **バイト列の String の書き換えは、1文字を1文字に写して `.str` と同じ計算をする**（`byteEditO`）: ASCII-8BIT の1バイトと壊れた UTF-8 の1バイトを
  使われない文字に写し、`strAsetE`・`strSliceBangO` で位置を決めて、写し戻す。例外は CRuby の `rb_str_update` の順（負の長さ、エンコーディング、位置）
- **凍結と引数の例外の順は、メソッドごとの表にする**（`strFrozenFirst`・`strFrozenArity`）: CRuby 4.0.4 で総当たりして決めた。
  `replace(1)` は凍結が先、`insert(9, "x")` は位置の例外が先になる
- **どの版にもない名前だけ、知らないエンコーディングの例外にする**: CRuby の `Encoding.name_list` にある名前で意味論にないものは対象外
- **US-ASCII は、これまでどおり ASCII だけの String として扱う**: `encoding` を聞けば対象外。名前のない制御文字を含むときは、`inspect` が
  `\x00`（UTF-8 は `\u0000`）と変わるので、US-ASCII にしたところで対象外にする
- **Spinel モードの大きさの上限**: `*` は 2^30 バイトを超えると `ArgumentError: string size too big`、`ljust` などは NoMemoryError。CRuby はメモリの
  量で変わるので、これまでどおり対象外

前から CRuby と違う値になっていた次の形も直した。

- `"abc".match("a.")` が nil になる。String のパターンを、記号の意味を消して正規表現にしていた（CRuby は `Regexp.new` と同じに読む）
- `"a b".match(" ").regexp` が `/\ /` になる
- 比べられないときの例外の文で、引用符の要る Symbol が `:a b` になる（正しくは `:"a b"`）
- `s[/(b)(c)?/, -1] = "x"` で、当たらなかった組の番号が負のまま出る
- `s.slice!` で先頭でない所の ASCII でない文字を除いて ASCII だけが残ったとき（`"abcé"` の `slice!(3)`。先頭を除く `"éabc"` の `slice!(0)` は true になる）、CRuby は `ascii_only?` が false のままで、Hash のキーとしても別になる。
  意味論はこの印を持たないので、CRuby モードでは対象外で止める
- トップレベルに `def call` があるファイルの `each_line.size` が nil になる。CRuby の `Enumerator#size` は、大きさが nil でも `call` を持つかを
  調べ、持てば呼ぶ。大きさの決まらない Enumerator を作りうるファイルは読まない
- 終わりが 2^63 - 1 の Range を `Struct#values_at` に渡すと、Spinel モードでも `[]` になる。Spinel は長さの計算が CRuby と違い、始まりが小さければ
  IndexError、2^63 - 2 なら `[nil]` になる。CRuby モードの Struct の長い Range も、例外の番号が1つずれていた。Struct は MatchData と同じく、
  いま足した数と長さの和で上限を調べる。Spinel の Array は同じ Range で終わらないので、Spinel モードでは対象外で止める
  両モードとも、長さの和が 2^63 以上になる形は、CRuby の結果が配列の空きの大きさで変わるので対象外にする

## 考えた別の案

- 理由ごとに読む側の書き換えにする: 引数の型は動かすまで決まらない。書き換えた文面に型の検査を足すと、証明の対象のコードが元と離れる
- `valid_encoding?`・`ascii_only?` の覚え（CRuby の coderange）を String の値に持たせる: 上の `slice!` を正しく写せるが、String の補題を全部書き直すことになる

## 残り

- 104 本のうち、対象外のままなのは 53 本。1つの理由は多くて数本: 作り方のわからない String への `<<`、書き換えできる String をそのまま `==`・`raise`・`*` に渡す形、
  ASCII だけの String を `setbyte`・`append_as_bytes` で ASCII でなくする形、ASCII でない文字の `succ` など
- `"abc".ljust(4, "hé")` のように、ASCII でない詰め物の ASCII の部分だけを使った結果は、CRuby では `ascii_only?` が false になり、Hash のキーとしても別になる。
  意味論は true にする。直すには `evalSend_str_ljust_utf8`・`evalSend_str_rjust_utf8` に前提を足す必要がある
