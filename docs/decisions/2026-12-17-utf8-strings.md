# ASCII でない文字（UTF-8）を含む文字列の扱い（2026-12-17、試作と方針の案）

docs/decisions/2026-11-30-string.md は、エンコーディングの差を避けるため、意味論の文字列を ASCII（0〜127）に限った。
ユーザーの問い（2026-12-17）「UTF-8 を含むすべての文字列で主張が証明できると嬉しいケースは多い（それ絡みでバグりやすい）。
ASCII しか想定しない関数では ASCII の文字列を区別して前提に置けば、既存の証明の書き直しは減るか」を受けて、表現を比べ、
1つを試作して既存の証明への影響を測った。2026-12-17 にユーザーが案 A と、下の「主張の変更」（`letters_call` に前提を足す）を承認した。

## 調べたこと: CRuby と Spinel の UTF-8 の文字列

`harness/utf8_check.rb`（この試作で足した差分テスト）で、`tests/utf8_probes/probes.txt` の式（`s = "héllo日本"` などの UTF-8 の文字列に
`length`・`[]`・`reverse`・`ljust`・`upcase`・`<<`・`bytesize`・`succ`・`format` などを当てたもの、220 個）を CRuby 4.0.4 と
Spinel 2026.10.25 で動かした。CRuby は `LC_ALL=C.UTF-8` で動かす（`inspect` は外のエンコーディングで変わる。ロケールが C だと
`"h\u00E9llo"` になり、Spinel は `"héllo"`）。

- **Spinel は UTF-8 の文字列を文字の単位で扱い、ほとんど CRuby と一致する**。`length` は文字の数、`bytesize` はバイトの数、
  `[]`・`reverse`・`ljust`・`center`・`index`・`chars`・`each_char`・`split`・`tr`・`delete`・`squeeze`・`sub`・`gsub`・`<=>`・
  `<<`・`insert`・`upcase`（`"é"` → `"É"`、`"ß"` → `"SS"`）も CRuby と同じ
- 違ったもの（Spinel のバグの候補。下書きはまだ作っていない）
  - `"あz".succ`: CRuby は `"ぃa"`、Spinel は `"あaa"`（桁の運びを ASCII の英数字だけで止める）
  - Unicode の大文字・小文字の特殊な場合: `"ǅ".downcase`（CRuby `ǆ`、Spinel `ǅ`）、`"Ǳ".capitalize`（CRuby `ǲ`、Spinel `Ǳ`）、
    `"ﬃ".upcase`（CRuby `FFI`、Spinel `ﬃ`）
  - `"é".b + "é"`: CRuby は `Encoding::CompatibilityError`、Spinel は長さ 4 の文字列
  - `"é".force_encoding("ASCII-8BIT")`: CRuby は通り、Spinel は FrozenError（リテラルを凍った文字列にしている）
  - `1.to_s.encoding`: CRuby は US-ASCII、Spinel は UTF-8
- 正しくない UTF-8（`"\xff"`）の `valid_encoding?` と `length`、ASCII-8BIT（`"é".b`・`233.chr`）の `length` は両者とも同じ

## 表現の候補

| 案 | 表現 | 良い点 | 困る点 |
| --- | --- | --- | --- |
| **A（推奨）** | `Value.str : String`（Lean の String）のまま。リテラルの「ASCII だけ」をやめ、ASCII を前提にした操作だけを操作ごとに対象外にする | Lean の `String` は Unicode のスカラー値の並びで、いつも正しい UTF-8。CRuby の UTF-8 の文字列の文字の操作（`length`・`[]`・`reverse`・`+`・`==`）は Lean の文字の並びの操作と同じなので、**定義も証明も変わらない**。UTF-8 のバイト順と文字の番号の順は同じなので `<=>` も同じ | 正しくないバイト列と ASCII-8BIT は表せない（対象外のまま）。US-ASCII と UTF-8 を区別しない（`encoding` は対象外のまま） |
| B | バイト列＋エンコーディング（`ByteArray × Encoding`） | CRuby の `RString` に近い。ASCII-8BIT・正しくないバイト列・`Encoding::CompatibilityError` を写せる | `Value.str` の型が変わるので、文字列の操作の定義と、文字列を扱う証明のほぼすべてを書き直す。文字の操作は毎回 UTF-8 の読み直しを通る |
| C | A に、あとで ASCII-8BIT のための別の値（`Value.bytes : ByteArray` など）を足す | A の良い点を保ったまま、`pack`・`b`・`byteslice` の途中で切れる場合に広げられる | バイナリと UTF-8 を混ぜる操作で `CompatibilityError` を写す規則が要る（そのときに決める） |
| D | 値の種類を分ける（ASCII の文字列と UTF-8 の文字列を別の構成子に） | ASCII だけの関数を型で区別できる | `<<`・`replace`・`insert` で、ヒープ上の同じ文字列が ASCII から UTF-8 に変わる。値の種類が途中で変わるので、構成子で分けても前提は消えない |

**A を推奨する**。ユーザーの案の「ASCII の文字列を前提に置く」は、A では値の種類ではなく述語 `isAscii s`（既存）で書く。
前提が要るのは「定義が ASCII を前提にしていた操作」だけで、文字の操作には要らない。B は表現の正確さで勝るが、
CRuby と Spinel が一致して扱う範囲（正しい UTF-8 の文字列）では A と同じ結果になり、書き直しの量が見合わない。
A の外（ASCII-8BIT・正しくないバイト列・`CompatibilityError`）は、Spinel の挙動も CRuby と違う所があり（上）、急いで入れる理由がない。

### エンコーディング（US-ASCII・UTF-8・ASCII-8BIT）

- UTF-8: リテラルと、文字列から作る文字列。意味論の `Value.str` はこれ
- US-ASCII: `Integer#to_s`・`Symbol#to_s`（ASCII の名前）などが作る。中身はいつも ASCII なので、UTF-8 と混ぜても
  CRuby の結果は UTF-8 の文字列で、文字の操作の結果は同じ。違いが見えるのは `encoding` だけなので、`String#encoding` は対象外のまま
  （Spinel は `1.to_s.encoding` を UTF-8 と答え、CRuby と違う）
- ASCII-8BIT: 意味論の値にしない。`"\xff"` のような正しくないバイト列のリテラルは `harness/ast.rb` が読まず、`233.chr`・`b`・
  `force_encoding` は今までどおり対象外
- `Encoding::CompatibilityError`: 正しい UTF-8 と US-ASCII の文字列どうしでは起きないので、A では意味論に出てこない。案 C で
  ASCII-8BIT を足すときに決める

## 試作したこと（案 A）

1. `harness/ast.rb` の `string_value`: 「ASCII だけ」を「正しい UTF-8」に変えた
2. `Eval.lean` の `evalStr`: リテラルをいつもそのまま値にした（`isAscii` の検査をやめた）
3. 差分テストで見つけた、ASCII を前提にしたまま残っていた操作を直した
   - `strSucc`（`succ`・`next`・String の Range の `succ` の歩み）: ASCII でなければ none（意味論の対象外）
   - `strWalkInit`: 1文字ずつ文字の番号で進むのを、両端が ASCII のときだけにした（CRuby は両端が1バイトのときだけ。
     `("あ".."う")` は `succ` で進むので対象外）
4. `strSendMore` の「レシーバが ASCII でなければ対象外」を、UTF-8 でも CRuby と同じになるメソッド（`strUtf8Names`: `strip`・`chomp`・
   `chop`・`chr`・`slice`・`[]`・`ljust`・`rjust`・`center`・`eql?`・`bytesize`・`getbyte`・`ascii_only?` など）では外した。
   バイトを数える `bytesize`・`getbyte` は UTF-8 のバイト（`utf8ByteSize`・`strBytes`）にし、`ascii_only?` は `isAscii` にした
5. 橋渡しの補題（`StrUtf8Lemmas.lean`）: `utf8ByteSize_of_ascii`（ASCII ならバイトの数は文字の数）、
   ASCII の前提のない `strLit_run_utf8`・`denoteArgs_str_utf8`
6. 強めた定理: `Specs/Palindrome.lean` の `reverse_rb_utf8`・`palindrome_rb_utf8`（ASCII の前提なし）。
   元の `reverse_rb`・`palindrome_rb` は主張を変えずに系として残した（証明は新しい定理を呼ぶ1行）

差分テストの結果（`make utf8-check`）: 220 個の式のうち、読めない 14、意味論が CRuby と一致 110、意味論の対象外 96、意味論が違う 0（Spinel が CRuby と違ったのは `"あz".succ` の1つで、意味論はそれを対象外にしている）。

### 既存の証明への影響（測った値）

`lake build` の全体（2213 のジョブ、`lean/SpinelSem/` の定理と補題 7357 個）を流し直して測った。

- **書き直しが要ったのは 2 個（約 0.03%）**。どちらも1文字の String の Range（`("a".."e")`）で、両端が ASCII の前提を足した
  - `StringRangeLemmas.strWalkInit_chr`（補題）: 前提 `ha`・`hb` を足し、証明の `simp` に渡した（1行）
  - `Specs/StringRangeSpec.letters_call`（仕様の定理）: 前提 `hy : y.toNat < 128` を足した（`x ≤ y` なので `x` の前提は従う）。
    定理の主張を弱める変更で、2026-12-17 にユーザーが承認した（下の「主張の変更」）
- ほかの定理は1つも変えずに通った。理由は2つ
  - 文字の操作（`length`・`[]`・`reverse`・`+`・`==`・`<=>`）は、Lean の文字の並びの操作のままで UTF-8 の CRuby と同じなので、定義を変えていない
  - それまでの段階が、ASCII を前提にした操作のほとんどに `isAscii` の検査をすでに入れていた（`isAscii` は 52 個のファイルに 195 回）。
    検査を残したまま、検査の外にあった `succ` と Range の2つを足しただけなので、ASCII の文字列についての計算は変わらない
- `bytesize`・`getbyte`・`ascii_only?` の定義は変えたが、これらについての既存の補題はなかった。橋渡しの補題 `utf8ByteSize_of_ascii` を足した
- 強めた定理（`reverse_rb_utf8`・`palindrome_rb_utf8`）は、元の証明の `denoteArgs_str hs` を `denoteArgs_str_utf8` に変えただけで通った

ユーザーの案の「ASCII の文字列を前提に置く」形は、この結果では新しい仕組みとしては要らない。前提が要るのは、意味論が ASCII でない文字を
対象外にした操作（`succ`・1文字の Range、今後の段階でも残すもの）についての定理だけで、それは既存の `isAscii` で書ける。

### 主張の変更

`letters_call` に前提 `hy : y.toNat < 128` を足した（弱める変更）。変更前の主張は、ASCII でない1文字どうしの Range も文字の番号で進むと
述べていたが、それは CRuby と違う（CRuby は両端が1バイトのときだけ文字の番号で進み、ほかは `succ` で進む。`("\u07FF".."\u0801")` は
`"\u07FF"` のあとに `"\x01"` のような文字が続く。ランダムな 2000 組のうち 117 組が文字の番号の並びと違った）。変更前は
リテラルが ASCII だけだったので、ASCII でない文字の Range は Ruby のプログラムからは作れず、表に出なかった。

## 本実装の段階の切り方（案）

1. **段階 U1（この PR を仕上げたもの）**: リテラルの制約を外す・`succ` と Range を直す・`strSendMore` の文字の操作を開ける・
   差分テストを `make check` に入れる・`reverse_rb_utf8` のような強めた定理
2. **段階 U2: 引数の文字列も UTF-8 に**: `strArgChars?`（`include?`・`index`・`start_with?`・`delete_prefix`・`count`・`tr`・`sub`・
   `gsub` などの引数）と `ljust` の詰め物、`casecmp`・`between?`・`clamp`。どれも文字の並びの操作なので、定義は ASCII の検査を
   外すだけ。差分テストの式を足して確かめる
3. **段階 U3: 書き換えできる String（ヒープ）と配列にする操作**: `upcase!` などの `!` のメソッド、`chars`・`bytes`・`codepoints`・
   `each_byte`・`lines`・`partition`・`scan`、`s[i] = t`。`bytes`・`each_byte` は UTF-8 のバイトにする
4. **段階 U4: 大文字・小文字と `inspect`**: Unicode の大文字・小文字（CRuby は Unicode の表を使う。Spinel は特殊な場合が違う）は、
   表を意味論に持つか、ASCII 以外を対象外のままにするかを決める。`inspect`・`dump`・`p` は `\u` を使うかが外のエンコーディングで
   変わるので、UTF-8 のロケールを前提にするかを決める
5. **段階 U5（必要になったら）: 案 C**: ASCII-8BIT の値と `Encoding::CompatibilityError`、`b`・`force_encoding`・`pack`・
   バイトの途中で切る `byteslice`

正規表現（ASCII でない文字列との照合、ASCII でないパターン）は、`RegexOps.lean` の文字クラスの読み方が ASCII 前提なので、U4 の後に別に決める。

## 見送ったこと

- 案 B（バイト列＋エンコーディング）: 上の理由
- Spinel のバグの候補（上の5つ）の下書き: 本実装の段階で、非公開の下書きの置き場所に足す
- `String#encoding`・`Symbol#inspect`（ASCII でない名前）・`to_sym` の Symbol の表示
