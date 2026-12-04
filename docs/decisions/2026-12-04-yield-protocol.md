# 「値を順にブロックに渡す呼び出し」の証明を組み直す（2026-12-04）

段階79 のあとの「コードの検証とリファクタリング」のスレッドで、段階60〜78 の `chunk`・`chunk_while`・`slice_when` の
Enumerator の補題のファイル（14 個、約 10,300 行）を読み直して組み直した。**定理の主張・意味論・信頼する基盤は変えていない。**
変えたのは、定義と定理の置き場所と、証明の書き方だけ。

## 何が問題だったか

`xs.chunk { |x| key }` の Enumerator の `each` は、次の3段の呼び出しを重ねたもの（`chunk_while`・`slice_when` も同じ形）。

    Enumerator の each・%each_pack  →  組の配列 [xs, pr] の %chunk_y  →  配列 xs の %chunk_p(pr)

段階60〜78 では、新しい形（キーに Symbol・nil を許す、ブロックが番地を書き換えてよい、ブロックが `break` してよい、
予約された Symbol のキーで例外になる、…）を足すたびに、3つの段のそれぞれで評価器を開き直していた。その結果:

1. **ほぼ同じ証明が並んでいた。** いちばん下の `%chunk_p` の仕様は 6 本あり、それぞれ 200〜450 行で、合わせて約 2,100 行。
   違いは数行ずつ。上の2段（`%chunk_y`・`%each_pack`・`each`）は 20〜50 行の証明が約 25 本。`chunk_while`・`slice_when` にも
   200 行あまりの写しが 1 組あった
2. **どれが本質かが見えなかった。** 6 本のうち 4 本は、残りの 2 本から数行で出る（`break` しないブロックは `break` してよい
   ブロックの特別な場合、キーが Integer・true / false・String だけの場合は Symbol を許す場合の特別な場合）
3. **置き場所が段階の順のままだった。** 前提の形（述語）は 6 つのファイルに、`chunk` の区切りのモデルとその性質は 8 つの
   ファイルに分かれていて、意味論の評価によらない補題（区切りをつなぐと元の列、など）が評価器の補題の中に混ざっていた

## 決めたこと

### 1. 約束ごとを1つのファイルに集める（`YieldProtocol.lean`）

「値を順にブロックに渡す呼び出し」がどう振る舞うかを言う述語（`ChunkYields`・`ChunkYieldsW`・`PackStopsW`・`ChunkStopsW`・
`ChunkErrW`・`ChunkErrStopsW`）と、ヒープの書き換え `HeapUpd` を1つのファイルに置き、述語どうしの関係を定理にした。

    ChunkStopsW（P が常に成り立つ）→ PackStopsW → ChunkYieldsW →（W が空）→ ChunkYields
    ChunkErrStopsW → ChunkErrW

新しい呼び出しについては、左の端の形（ブロックが `break` してよい形）を1つ示せば、残りは系になる。

### 2. モデルと評価器の補題を分ける

| ファイル | 中身 | 意味論の評価 |
| --- | --- | --- |
| `ChunkModel.lean` | `chunk` の区切りのモデル（`chunkRuns`・`chunkRunsK`）とキーの種類（`PlainKey`・`NormKey`・`ChunkKey`・`ReservedSym`） | よらない |
| `ChunkRunLemmas.lean` | `chunk` の区切りの中身の性質（つなぐと元の列・空でない・となりのキーは違う・区切りの中の要素とキー・区切りの数） | よらない |
| `SliceModel.lean` | `chunk_while`・`slice_when` の区切りのモデル（`sliceRuns`・`sliceCut`） | よらない |
| `SliceRunLemmas.lean` | その区切りの中身の性質（となりどうし・連続した部分・極大性・両どなりで切れている・長さの最大） | よらない |
| `ChunkPLemmas.lean` | `chunk` の中心の繰り返し `%chunk_p` がモデルどおりに動くこと | 開く |
| `ChunkEachLemmas.lean` | `chunk` の受け渡しの段（`%chunk_y`・`%each_pack`・`each`）と、Enumerator を作る `%chunk_e` | 開く（段ごとに等式 1 つ） |
| `SliceEachLemmas.lean` | `chunk_while`・`slice_when` の中心の繰り返しと受け渡しの段 | 開く |

モデルのファイルは `Eval.lean`（値の型）だけに依存する。Ruby のコードの仕様で区切りの中身を言うときは、
`ChunkRunLemmas.lean`・`SliceRunLemmas.lean` を見ればよい。

### 3. 中心の繰り返しは「要素1つぶんの補題 + 終わり方ごとに 1 本」

`ChunkPLemmas.lean`。繰り返しの不変条件 `ChunkPInv` を定義し、評価器を開くのは次だけにした。

- `chunk_p_step`: キーが `ChunkKey` の要素1つぶんで、不変条件が1つ進むか、ブロックの `break` で止まる
- `chunk_p_step_reserved`: キーが予約された Symbol の要素では、決まった RuntimeError で止まる
- `arr_chunk_p_stopsK`（正常に終わる）・`arr_chunk_p_errStopsK`（途中で例外になる）: 上の2つを繰り返しに当てたもの

段階60〜78 のほかの形（`arr_chunk_p_yields`・`_yieldsW`・`_yieldsF`・`_yieldsK`・`_stopsF`・`_errK`）は、述語どうしの関係と
`chunkRunsK_zip_of_plain`（キーがふつうなら2つのモデルは同じ）から 1〜2 行で出る。`chunk_while`・`slice_when` も、いちばん一般の
`arr_slice_p_stopsF_v` だけを証明し、残りを系にした。

### 4. 受け渡しの段は「メソッドを開く等式 + 共通の補題」

上の2段は、どれも「受けた値をそのまま `yield` するブロックをつけて、1つ下の段を呼ぶ」だけ。そこで、段ごとに示すのは
**メソッドを開く等式** だけにした: その段の呼び出しは、1つ下の段の呼び出しに `blockCallEnd`（ブロックつきの呼び出しの
後始末）をかぶせたものに等しい（`arr_chunk_y_unfold`・`arr_slice_y_unfold`・`enumr_fwd_pack_unfold`・`enumr_fwd_each_unfold`）。
この形の呼び出しについては、`YieldProtocol.lean` の `packStopsW_layer`・`chunkErrStopsW_layer` が、下の段の仕様から上の段の
仕様を出す。

Enumerator の段は、覚えているメソッドが `%chunk_y`・`%chunk_while_y`・`%slice_when_y` のどれでも同じなので、メソッドの名前を
引数にした形（`FwdMeth`、`enumr_fwd_pack_stops`・`enumr_fwd_each_stops` など）で 1 回だけ示し、`chunk` と `chunk_while`・
`slice_when` で共有した。

### 5. 段階60〜78 の定理は消さずに、系として残す

名前も主張もそのまま。Ruby のコードの仕様（`Specs/`）と、`map`・`select`・`take_while` などの一般の仕様は書き換えていない。
消したのは、置き換えた証明の中だけで使っていた定義 `ChunkCur` と補題 `runRF_done` の 2 つ。

## 新しい形を足すとき

ブロックなしで Enumerator を作るメソッド（たとえば `each_slice`・`each_cons`）を足すなら、次の順にする。

1. 区切りのモデルを、意味論の評価によらない関数として書く（`ChunkModel.lean`・`SliceModel.lean` にならう）
2. 中心の繰り返しについて、`PackStopsW`（例外で止まりうるなら `ChunkErrStopsW` も）を 1 回だけ示す。繰り返しが長ければ、
   不変条件を定義して要素1つぶんの補題を切り出す
3. その上の段は、メソッドを開く等式を示して `packStopsW_layer` を当てる。Enumerator が覚えるメソッドなら、名前を `FwdMeth` に足す
4. `map`・`select`・`partition`・`take_while`・`each_with_index` などの一般の仕様は、`ChunkYieldsW`・`PackStopsW` を前提に
   しているので、そのまま使える
5. Enumerator のメソッドの一般の仕様を新しく足すとき、正常に終わる形（`*_yieldsW`）と例外で止まる形（`*_errW`）の両方が
   要るなら、証明を 2 回書かない。「メソッドを開く等式」と「ブロック1回ぶんの補題」を切り出して、2つの形で共有する
   （段階63〜78 の 9 組は 2 回書いたまま残っている。下の「やらなかったこと」）

## 確かめたこと

- **定理の主張が変わっていないこと**: 組み直す前と後の両方をビルドし、`lean/SpinelSem/` の全定数（前は 6,320 個）について、
  Lean が持っている型の式（定義は値の式も）を機械で比べた（`scripts/statement-diff.sh`。下の節）。前からある 6,318 個は、
  種類も型も、定義の値も同じ。違いは、消した 2 つ（`ChunkCur`・`runRF_done`）と、足した 40 個（足した定義・補題 28 個と、
  構造体 `ChunkPInv` から自動でできる 12 個）だけ。ファイルを移したのは 201 個
- 別の確かめとして、ソースの上でも、前からある定理の主張の文字列が同じことを見た
- Lean 全体のビルドが警告なしで通り、`make check` が通る（公理の検査 `scripts/AxiomAudit.lean` を含む）

| | 前 | 後 |
| --- | --- | --- |
| 対象のファイル | 14 個、10,323 行 | 19 個、8,538 行（冒頭の説明を増やしたうえで） |
| 証明を書き直した定理 | 39 本、証明 3,008 行 | 同じ 39 本、証明 228 行（37 本は系、中心の 2 本は要素1つぶんの補題から） |
| 足した定義・補題 | | 28 個、749 行（不変条件・要素1つぶんの補題・メソッドを開く等式・共通の補題など） |

## 主張が変わっていないことの照合（`scripts/statement-diff.sh`）

証明を書き直したりファイルを移したりしたあとで、定理の主張と定義が変わっていないことを機械で確かめる道具を足した。

    scripts/statement-diff.sh [基準のコミット]      （既定は origin/main）

基準のコミットを一時的な作業ツリーに取り出し、今の作業ツリーと両方をビルドして、`lean/SpinelSem/` の全定数の型（定理なら主張）と
定義の値のハッシュを比べる（書き出すのは `scripts/StatementDump.lean`、比べるのは `scripts/statement_diff.rb`）。前からある名前の
型か定義の値が変わっていれば失敗する。消えた名前・足した名前・移した名前は知らせるだけ。2つのビルドが要るので `make check` には
入れていない（今のビルドの成果物を写してからビルドするので、かかるのは基準との差のぶんだけ）。

比べるのは Lean が持っている式で、ソースの文字列ではない。式の意味に関わらないのに置き場所や並びで変わるものが 3 つあり、
ならしてからハッシュをとる。ならさないと、ファイルを移しただけの定理や定義が「変わった」と出る（今回は、はじめの版の道具で定理 83 本と定義 7 個がそうなった）。

1. 束縛変数の名前の印: `(· + 1)` や `fun _ => ...`、パターンマッチの定義では、束縛変数の名前に、置いてあるモジュールの名前の
   入った印がつく
2. 主張の中の証明の項: `ks[i]'(by omega)` の `by omega` のところ。Lean はこれを補助の定理に切り出して使い回し、どれが使い
   回されるかは定理の並びで変わる。命題の証明はどれも等しいので、すべて同じ印に置き換える
3. 補助の定数の名前: パターンマッチの `match_1`、整礎再帰の `_unary`、`deriving` が作る関数、`private` の定義。名前の代わりに、
   その定数の中身（型と値）のハッシュを入れる。パターンマッチの場合分けだけを変えた定義も、これで違いとして出る

道具が違いを見つけることは、わざと変えた定義と定理で確かめた（場合分けだけを変えた定義・値を変えた定義・主張を変えた定理は
「変わった」と出て、主張の中の証明だけを変えた定理・別のファイルに移した定義は出ない）。自動でできる `noConfusion` の型
（113 個）は型の推論にかけられないので、証明の項を置き換えずにそのまま比べる（比べ方はきびしくなる）。定理の値（証明）は比べない。

## やらなかったこと（次の候補）

- `chunk_p_step`（約 370 行）の中の繰り返し: 「閉じた区切りをブロックに渡す」形が 4 か所、変数の表が保たれることの確認が
  場合ごとにある。補題に切り出せば短くなる
- `chunkYieldsW_fwd`・`chunkStopsW_fwd`・`chunkErrW_fwd`・`chunkErrStopsW_fwd` の 4 本は証明がほぼ同じ（前提と結論の両方が
  違うので、互いの系にはならない）
- Enumerator の `to_a`・`select`・`reject`・`map`・`filter_map`・`partition`・`each_with_index`・`take_while`・`drop_while` の
  一般の仕様は、正常に終わる形（`*_yieldsW`）と例外で止まる形（`*_errW`）で、証明の 9 割が同じ。メソッドごとに
  「メソッドを開く等式」と「ブロック1回ぶんの補題」を切り出せば、受け渡しの段と同じやり方で半分ほどになる見込み
- `enumr_fwd_pack_unfold` と `enumr_fwd_each_unfold` は、`%each_pack` か `each` かが違うだけの同じ手順

## 信頼する基盤

変わらない。意味論（`Eval.lean`）・`harness/ast.rb`・凍結した主張には触れていない。
