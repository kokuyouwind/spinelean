# ASCII でない文字の大文字・小文字、casecmp?、inspect と dump（段階 U4、2026-12-18）

docs/decisions/2026-12-17-utf8-mutable.md の続き（案 A。`Value.str` は Lean の `String` のまま）。U3 まで意味論の対象外にしていた、
ASCII でない文字を含む文字列の大文字・小文字の写しと `inspect` を意味論に入れる。

## 決めたこと

- **表は固定した CRuby から作る。** `harness/unicode_tables.rb` が CRuby 4.0.4（Unicode 17.0.0）で全部の文字（サロゲートを除く
  U+0000〜U+10FFFF）の `upcase`・`downcase`・`capitalize`・`swapcase`・`downcase(:fold)` と、`inspect` がそのまま書くかを調べ、
  `lean/SpinelSem/UnicodeData.lean`（生成物）に書き出す。Unicode の UnicodeData.txt・SpecialCasing.txt・CaseFolding.txt から作らないのは、
  CRuby（Onigmo）がどの規則を使うか（語末のシグマ・トルコ語の i を扱わないなど）まで写すため。`make check` の `unicode-tables` が
  生成物と CRuby の結果の一致を確かめる
- 表は1文字ずつの写しで、文字列の写しはそれをつないだもの（`capitalize` は先頭の文字だけタイトルケースの写し、残りは `downcase`）。
  CRuby の文字列の写しがこの読み方と同じことを、生成器が乱数で作った 2000 個の文字列で確かめてから書き出す。CRuby は文脈を見ない
  （`"ΣΑΣ".downcase` は `"σασ"`）。1文字が2文字以上に写ることがある（`"ß".upcase` は `"SS"`、`"ǅ".swapcase` は `"dŽ"`）
- 表の形: `(lo, hi, step, delta)`（lo から hi まで step おきの文字は番号に delta を足す）の並びと、2文字以上に写る文字の表。
  `capitalize` の先頭・`swapcase`・`downcase(:fold)` は、`upcase`・`downcase` から決まる基本の写しと違う文字だけを持つ（`UnicodeCaseOps.lean`）
- `upcase`・`downcase`・`capitalize`・`swapcase`（Symbol も）、`upcase!`・`downcase!`・`capitalize!`・`swapcase!` は、ASCII でない文字を含む
  ときは表の写しを使う。ASCII だけの文字列は前と同じ定義のまま（`Char.toUpper` など）にして、既存の証明と `decide +kernel` の計算を
  変えない。表の写しは ASCII の文字では同じになることを `UnicodeCaseLemmas.lean` で示し（128 文字を `decide +kernel`）、
  ASCII かどうかによらない補題（`evalSend_upcase_utf8` など）を足した
- `casecmp?` は両方を `downcase(:fold)` の表で畳み込んで比べる（`ucCasecmpP`）。`casecmp`（? なし）は CRuby でも ASCII の英字だけを比べる（U2 のまま）
- **`inspect` は UTF-8 のロケールを写す。** CRuby の `rb_str_inspect` は、文字列のエンコーディングが `Encoding.default_external`
  （ロケールで決まる）と同じときだけ、表示できる ASCII でない文字をそのまま書く。意味論は UTF-8 のロケール（ふつうの環境。
  `LC_ALL=C.UTF-8`）を前提にし、表示できる文字（`printRanges`）はそのまま、ほかは `\uXXXX`（U+FFFF まで）・`\u{XXXXX}` にする。
  C ロケール（US-ASCII）の CRuby とは合わない。差分テスト（`make utf8-check`）は C.UTF-8 で動かしている
- `dump` は ASCII でない文字をいつも `\u` にする（ロケールによらない）。ASCII でない文字列の `dump` も意味論に入れた
- Symbol の `inspect`: ASCII でない文字は英字と同じに扱う（CRuby の `is_identchar`）。`:é?`・`:Éa=`・`:日本` は引用符なし。
  表示できない文字も引用符なしでそのまま書く（`:"\u0085"` の `inspect` は `:` と U+0085）

## 見送ったこと

- 書記素（`grapheme_clusters`・`each_grapheme_cluster`）の ASCII でない文字列: UAX #29 の規則と書記素の分類の表が要る。
  Onigmo は `\p{Grapheme_Cluster_Break=…}` を持つので同じやり方で表を作れる（次の段階の候補）
- `upcase(:ascii)`・`downcase(:turkic)` などのオプション
- `succ`・`next` の ASCII でない文字列（U1 と同じ。CRuby は UTF-8 のバイト列で桁を運ぶ）
- C ロケールの `inspect`（ASCII でない文字を全部 `\u` にする）。意味論のパラメータにはしない
