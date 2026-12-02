# 2026-12-02 BalasRuby 段階35: ランダム差分テストに組み込みメソッドを入れ、ブロックつきの upto・downto・each_char・each_slice を足す

## 背景

段階34（PR #48）で Array・Integer・String のよく使う組み込みメソッドを意味論に足したが、ランダム差分テスト（`harness/fuzz.rb`）には入れていなかった。
また段階33・34 の調査（`tests/balas_survey/`）で、ふつうの Ruby が通らない理由に `upto`・`downto`・`each_char`・`each_slice` のブロックつきのメソッドが残っていた。

段階35 のスレッドで、まず承認の要らないランダム差分テストへの追加を進め、ブロックつきのメソッドの追加は決定カードで提案した。
ユーザーが「4つとも足す」を選んだ（2026-12-01、サブセットへの機能の追加として承認済み）。

## A. ランダム差分テストに段階34 のメソッドを入れる（`harness/fuzz_gen.rb`・`harness/fuzz.rb`）

### 作るもの

プログラムの最後に足す（足すかどうかと中身は別の乱数 `seed ^ 0x5eed35` で決める。約 35%。足さないプログラムは段階34までとまったく同じ）。
`--builtins` で全部のプログラムに足す。

- Integer の `(e).even?`・`odd?`・`zero?`・`abs`・`(((e) % 95) + 32).chr`（chr は印字できる ASCII だけ。名前のない制御文字は意味論の対象外なので作らない）
- Integer の配列 `aN = [e, ...]` と `(aN << (e))`・`first`・`last`・`empty?`・`include?(e)`・`reverse`・`join`・`join(sep)`
- String の式（リテラル・chr・`+`・`s * ((e) % 4)`・`reverse`・`upcase`・`downcase`）と `empty?`・`include?(s)`・`ord`（空なら ArgumentError）・
  `split`・`split(sep)`・`chars`。String の配列にも `first`・`include?`・`reverse.join(sep)`・`length` を続ける
- B で足したブロックつきのメソッド `((e) % 3).upto(uN) do |i| ... end`・`downto`・`sN.each_char do |c| ... end`・`aN.each_slice(k) do |sl| ... end`
  （本体は外の Integer の変数への代入と `puts`、ときどき `next`・`break`）。`upto`・`downto` の終わりは、ブロックの中で書き換えない新しい変数にする
  （書き換えると Spinel だけ回数が変わる。下の「見つけた Spinel のバグ」の1）

プログラム生成器の AST に `[:str, s]`・`[:sbin, op, a, b]`・`[:msend, ty, recv, name, args]`・文 `[:bloop, recv, name, args, x, body]` を足し、
描画・JSON・縮小（`map_expr`・`expr_slots`・`type_of`）を対応させた。Prism で読み直した JSON との一致は毎回確かめている。

### 分類の手直し

- 既知のバグの説明（`explain_known_bug`）: Proc を含むプログラムでは、書き換えた後のあふれも Lean(spinel) の対象外になる。
  そこまでの出力が同じで Spinel が RangeError なら、そのバグで説明できたとみなすようにした（段階13 の `spinel-out-of-model` と同じ考え方）。
  これで、評価順のバグ（バグ1）が Proc を含むプログラムで起きたものを `spinel-bug:call-args-right-to-left` に分類できる
- 既知のバグに `neg-proc-call-twice`・`range-each-break-endpoints`、コンパイルのバグに `promoted-int-methods-refused`・
  `empty-hash-literal-string-key`（段階17 の生成器は空の `{}` を作るので、段階18 で見つけたバグがここでも出る）を足した

## B. ブロックつきの upto・downto・each_char・each_slice（`lean/SpinelSem/Eval.lean`）

CRuby 4.0.4 と固定した Spinel で挙動を確かめた（`tests/programs/block_builtins*.rb`・目標プログラム `block_tools.rb`）。

1. **`blockSendO` に場合を足した**（`Expr`・`HeapObj` は変えない）
   - `n.upto(m)`: `(n..m).each` と同じ `rangeNext n m false` で回し、受け手 `n` を返す
   - `n.downto(m)`: `downNext n m`（i 回目は `n - i`、`m ≤ n - i` の間）で回し、受け手を返す
   - `s.each_char`: `charNext s`（i 回目は i 文字目の1文字の String）で回し、受け手を返す
   - `ary.each_slice(k)`: k が正でなければ ArgumentError `invalid slice size`。そうでなければ `sliceNext a k`（`i * k` がいまの長さより小さい間）で回し、
     `sliceBlk` が i 回目の直前のいまの配列の `i * k` 番目から k 個の新しい配列をヒープに置いてブロックに渡す。受け手を返す（Ruby 3.1 から）。
     CRuby の `each_slice` は `each` で要素を集め、k 個たまるたびにブロックを呼ぶ。要素はブロックを呼ぶ前に読むので、ブロックが受け手に要素を足しても
     「i 回目の直前のいまの配列から切り出す」と同じになる（`block_builtins.rb` で確かめた）
   - `upto`・`downto` の終わりは呼び出しのときに一度だけ決まる（評価器は値を受け取る）。`break v` はどれも v を返す（`catchBrkO`）
2. **凍結した定理は主張も証明も変えずに通った**（評価器と翻訳がどちらも `blockSendO` を呼ぶため）。`DenoteProof.lean` の `blockSendO_congr`・
   `blockSendO_eventually`（凍結していない補題）に、`each_slice` の場合のための `sliceBlk_congr`・`sliceBlk_eventually`・`eachSliceO_congr`・
   `eachSliceO_eventually` を足した
3. **`harness/ast.rb`**: `BLOCK_SENDS` に `upto downto each_char each_slice`、引数を読む `BLOCK_SENDS_WITH_ARGS` に `upto downto each_slice` を足した
4. **書き換えの案**（`harness/balas_hints.rb`）: `upto`・`downto`・`each_char` の案を消した。`tests/balas/many_problems.rb` はまだないメソッド
   `step`・`each_with_object` に入れ替え、`tests/balas/rewrites.rb` から `upto`・`downto`・`each_char` の書き換えを外して `step` の書き換え（`while`）を足した
5. **仕様の証明の補題**（`BlockBuiltinLemmas.lean`）: `upto_inv`・`downto_inv`・`each_char_inv`・`each_slice_inv`（繰り返しの不変条件。`each_range_inv` と同じ形）、
   `each_slice_nonpos`、`sliceAt_join`（分けた部分をつなぐと元に戻る）、`sliceAt_length`（最後のほかはちょうど k 個）
6. **目標プログラム** `tests/programs/block_tools.rb`（`bin/balas add` で `BlockTools` として登録）: `Specs.BlockTools` に
   `sum_upto_call`（`upto` で `rangeSum a b`）、`sum_downto_call`（`downto` で逆から足した和。`downSum_eq_rangeSum` で `rangeSum b a` と同じ）、
   `count_char_call`（`each_char` で1文字の数）、`count_slices_call`（`each_slice(k)` で分けた数。分けた配列がヒープの末尾に増える）

## 見つけた Spinel のバグ（下書きは reports/、未提出）

1. **`upto`・`downto` の終わりの変数の読み直し**（`reports/2026-12-02-upto-limit-reread.md`、`tests/programs/spinel_bug_upto_limit.rb`）:
   `1.upto(n) { n = 1 }` で Spinel だけ回数が変わる。`n.times { n = 1 }`（段階7 で見つけた受け手の読み直し）と同じ形。B のテストを書いていて見つけた
2. **`-q.call(x)` が Proc を2回呼ぶ**（`reports/2026-12-02-neg-proc-call-twice.md`）: ランダム差分テストで見つけた。単項マイナスの下の Proc の呼び出し（と引数の評価）が2回起きる
3. **`(a..b).each` の両端を右から、ブロックに `break` があると2回評価する**（`reports/2026-12-02-range-each-break-endpoints.md`）: ランダム差分テストで見つけた
4. **Bignum に昇格しうる Integer への `chr`・`upto`・`downto` をコンパイルできない**（`reports/2026-12-02-promoted-int-methods-refused.md`）:
   `while` の中で掛け算した変数などに `chr` を呼ぶと Spinel がコンパイルを断り、`upto`・`downto` の終わりだけが昇格しうるときは型の合わない C を出す

2〜4 と、分類できずに残った2本（下）は、段階34 のメソッドを足す前からある生成器の部分（Proc・Range・Hash・`while`）で起きている。

## 結果（2026-12-02、Spinel 2026.10.25 / 2814693f6）

縮小なし。`--builtins` は全部のプログラムに段階34・35 のメソッドの文を足したもの。

| シード | 生成器 | 本数 | 一致 | 既知 | 未分類 |
|---|---|---|---|---|---|
| 502〜504 `--builtins` | A の最初の版（ブロックつきのメソッドなし） | 900 | 522 | 372 | 6 → 2 |
| 601 `--builtins` | 最終版 | 300 | 161 | 137 | 2 → 0 |
| 602〜604 `--builtins` | 最終版 | 900 | 510 | 386 | 4 |
| 605（ふつう） | 最終版 | 300 | 181 | 118 | 1 → 0 |

「6 → 2」「2 → 0」は、上の分類の手直しの前と後。残った2本（502:75・504:18）は、評価順のバグ（バグ1）の変種らしいもの
（Proc を含み、Lean(spinel) が対象外になる前の出力の順番だけが違う。引数の評価順を C のコンパイラに任せているので、書き換えで正確に真似られない）。
既知の多くは `spinel-out-of-model`（`while`・Proc を含むプログラムの整数のあふれ）。

602〜604 の未分類の4本のうち3本（603:291・604:30・604:61）は、Spinel が型の合わない C を出すコンパイルエラーで、どれも段階34・35 のメソッドではなく
以前からある生成器の部分（`p0 && yield(p0)` と return するブロック、`&b` の Proc の呼び出しを入れ子にした式、`while` の中で配列の要素を掛けて昇格しうる変数）で起きている。
既知の書き換えでは説明できなかったが、段階36 で縮小して分類した（docs/decisions/2026-12-02-fuzz-unclassified.md）。残りの1本（604:160 の `semantics-cruby`）は、同時に `make check` が
`spinel-sem` を作り直していたときのもので、流し直すと3回とも一致した。
605:44 の `harness` は、段階18 の生成器のブロックの引数 `x<n>` がトップレベルの変数 `x<n>` と同じ名前になり、ブロックの引数が外の変数を隠していたもの
（以前からある生成器の誤り）。ブロックの引数の名前を `bx<n>`・`by<n>` に変えて直した。

## 外したもの（理由）

- **Range の `each_slice`、`each_with_object`・`step`・`each_char` 以外の String の繰り返し**: 今回の承認の範囲の外。`each_with_object` は `each` と外の変数で書ける
- **ブロックなしの `upto`・`each_char`・`each_slice`（Enumerator）**: 意味論に Enumerator がないので対象外のまま
- **Integer でない終わりの `upto`・`downto`**（`1.upto(2.5)` など）: 意味論の対象外
