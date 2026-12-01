# 2026-12-01 BalasRuby 段階34: よく使う組み込みメソッド

## 背景

段階33 で、ふつうに書いた Ruby のプログラム 17 本（`tests/balas_survey/`）を `bin/balas check` に通すと、そのまま通るのは 0 本だった。
書き換えれば済むものも多かったが、`xs << v`・`n.even?`・`xs.first`・`s.split` のような毎日書く形を書き換えさせるのは入口として重い。
段階33 のスレッドの決定カードで、ユーザーが次の段階として「よく使う組み込みメソッド」を選んだ（サブセットへの機能の追加として承認済み）。

CRuby 4.0.4 と固定した Spinel で、下の挙動を1つずつ確かめた（`tests/programs/builtins_*.rb`・目標プログラム `word_tools.rb`）。
CRuby と Spinel で違ったのは、int64 の最小値の `abs`（CRuby は多倍長、Spinel は RangeError。ほかの Integer のあふれと同じ known-diff）と、
名前のない制御文字の `chr` の `inspect`（下の「外したもの」）だけだった。

## 決めたこと

1. **足したメソッド**（`Expr`・`HeapObj` は変えず、評価器の組み込みメソッドの場合を足しただけ）
   - Integer（`evalSend`）: `even?`・`odd?`・`zero?`・`abs`（Spinel モードで int64 をあふれると RangeError `integer overflow in abs`）・
     `chr`（32〜126 と名前のある制御文字 `\a \b \t \n \v \f \r \e` は1文字の String、0〜255 の外は RangeError `N out of char range`）
   - String（`evalSend`）: `reverse`・`upcase`・`downcase`（ASCII の文字列だけ。意味論の文字列は ASCII のリテラルから作るので、いまはいつも ASCII）・
     `empty?`・`include?(String)`・`ord`（空なら ArgumentError `empty string`）
   - String（`strBinOp`）: `s * n`（n 回つなぐ。負なら ArgumentError `negative argument`）
   - String の配列を作るもの（`strAllocO`）: `split`（引数なし）・`split(String)`・`chars`。`split` は Ruby の既定の limit 0 と同じく末尾の空の部分を除き、
     区切りが `" "` なら引数なしと同じ空白での分け方（`isRubySpace` の並びで分け、空の部分を作らない）、`""` なら1文字ずつ
   - Array（`arraySendO`）: `<<`（`push` と同じ）・`first`・`last`（空なら nil）・`empty?`・`include?`（段階19 の `count(x)` と同じ比べ方）・
     `reverse`（新しい配列）・`join`・`join(String)`
2. **`dispatchO` の String の場合を分けた**: `split`・`chars` は配列をヒープに置くので、純粋な `evalSend` では書けない。
   `dispatchO` の `.str s` の場合を `if f = "split" ∨ f = "chars" then strAllocO ... else liftE st (evalSend ...)` にした。
   評価器と翻訳（`RubyM.dispatch`）はどちらも `dispatchO` を呼ぶので、**凍結した `DenoteCorrect` / `RunDenoteCorrect` は主張も証明も変えずに通った**。
   凍結していない補題 `dispatchO_str`・`dispatch_str`・`dispatch_of_noObj` には前提 `(f = "split") = False`・`(f = "chars") = False` を足した。
3. **文字列リテラルどうしの等しさを決める simp の手続き `reduceStrLitEq`**（`StrLitSimp.lean`）: 2 の前提を `simp only [rubym]` が自分で示せるように、
   `"length" = "split"` を `False` に書き換える。Lean の組み込みの `String.reduceEq` は `rubym` の集合に入れられないので自分で書いた。
   証明の項は `decide`（`of_decide_eq_true` をカーネルが計算する）で、`native_decide` は使わない
4. **`harness/ast.rb`**: レシーバつきで読むメソッド名（`SENDS`）に `<< join reverse even? odd? zero? abs chr ord upcase downcase split chars` を足した
   （`first`・`last`・`empty?`・`include?` は Range・Hash のために前から入っていた）。どのクラスで使えるかは意味論が決め、使えない組み合わせは
   これまでどおり意味論の対象外になる
5. **書き換えの案**（`harness/balas_hints.rb`）: 足したメソッドの案を消し、`each_char` は `s.chars.each { |ch| ... }`、String の `<<` は
   意味論の対象外の理由から `s = s + t` の案を出す。`tests/balas/rewrites.rb` から、もう出さない案の確認を外し、`chars.each` を足した。
   `tests/balas/many_problems.rb` は、BalasRuby に入った `split`・`<<`・`even?` の代わりに、まだない `shift`・`each_char` を使う形にした
6. **仕様の証明の補題**（`BuiltinLemmas.lean`）: 足したメソッドを状態に当てた形（多くは `rfl` で `rubym` に入れる）と、
   `charsHas_iff`（`include?` は「続けて現れる」`List.IsInfix`）、`strChars_join`（`chars` をつなぐと元に戻る）、
   `strSplit_words`（引数なしの `split` の単語は空でなく空白を含まない）、`arr_include_ints_run` / `arr_include_strs_run`（`include?(x)` は `x ∈ xs`）
7. **目標プログラム** `tests/programs/word_tools.rb`（`bin/balas add` で `WordTools` として登録）: `Specs.WordTools` に
   `palindrome_call`（`s.downcase` を逆から読んでも同じか）、`parity_call`（`n.even?` で `"even"`・`"odd"`）、
   `count_words_call`（`text.split.length`、`split` の配列がヒープの末尾に増える）、`evens_call`（`each` と `even?` と `<<` で偶数だけを集めた新しい配列）

## 調査の流し直し（`$CRUBY harness/balas_survey.rb`）

| | 段階33 | 段階34 |
|---|---|---|
| そのまま通る | 0 / 17 | 4 / 17（`reverse_str.rb`・`wordcount.rb` が新しく通る） |
| 書き換えを含めて通る（`rewritten/`） | 11 / 17 | 14 / 17（`caesar.rb` は `each_char` を `chars.each` に、String の `<<` を `+` に書き換えて通る） |
| 機能を足さないと書けない | 6 / 17 | 3 / 17（`each_slice`・`format`・`Struct`） |

## 外したもの（理由）

- **名前のない制御文字と 128〜255 の `chr`**: CRuby の `n.chr` は US-ASCII（128〜255 は ASCII-8BIT）の文字列で、名前のない制御文字の `inspect` が
  `"\x00"` になる。Spinel は `"\u0000"` を出す。意味論の文字列はエンコーディングを持たないので、意味論の対象外にした。報告の下書きは
  `reports/2026-12-01-chr-control-inspect.md`
- **String の `<<`**: 意味論の String は値（書き換えられない）なので、同じ String を指す別の変数に変更が見える形を表せない。`s = s + t` に書き換える
- **`each_char`・`upto`・`downto`・`each_slice` などのブロックつきのメソッド**: ブロックの仕組み（`blockSendO`）に場合を足す必要があり、別の段階にする
- **`split` の回数の上限・正規表現、`join` の入れ子の配列、Float を含む配列の `include?`**: 意味論の対象外（`include?` は `count(x)` と同じく、
  Float の比較を同一性から始める CRuby の `rb_equal` の扱いを決めていない）
- **`String#*` で結果が 2^30 文字を超えるもの**: CRuby が長さの上限で ArgumentError にしうるので意味論の対象外
- **ランダム差分テスト**（`harness/fuzz_gen.rb`）にはまだ足していない
