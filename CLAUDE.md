# CLAUDE.md — spinelean

このリポジトリは **spinelean**（Spinel の非公式ツール）です。Spinel で書ける Ruby のコードをできるかぎり拾い、そのコードについての証明を Lean 4 で書けるようにします
（2026-12-05 に名前を spinel-proof から変え、目的を広げた。docs/decisions/2026-12-05-oss-name-purpose.md）。
証明そのものより「証明と実装のつながり」を最重要視します。Lean の意味論が Ruby のコードの挙動を正しく写していることは、
CRuby・Spinel・意味論の差分テストで支えます。

> クラウドのプロジェクトスレッドはリポジトリ直下の CLAUDE.md（と `.claude/rules/`）しか読みません。
> サブディレクトリに CLAUDE.md を置かず、ルールはすべてここに書いてください。
> `.claude/settings.json` の hooks や permissions もクラウドスレッドでは効かないので、
> 機械的に守らせたいルールは `make check` と CI で強制します。

## 取り組み（優先順）

1. **本命: Ruby で書いて Lean で証明する**（2026-11-30 に方向を変更。docs/decisions/2026-11-30-ruby-lift.md）
   人が書くのは **spinelean の Ruby**（CRuby と Spinel の両方で動く Ruby のサブセット。旧名 BalasRuby）の Ruby のコード。
   サブセットは決まった言語ではなく、Spinel で書ける Ruby に向けて広げていく対応範囲として扱う。
   Prism で読んだ AST を Lean の意味論の AST にし、内部の中間表現（今は `GenFn`）に **持ち上げ**、
   「この Ruby のコードを意味論で評価するとモデルどおり」の定理を出す。仕様の証明（例: `fibSpec`）は Lean で書く。
   持ち上げの正しさは「持ち上げた結果を生成し直すと元の AST とちょうど一致する」ことで示し、
   その先は検証済みコード生成の定理（`gen_codegen_correct` など）を再利用する。
   段階1（2026-11-30、docs/decisions/2026-11-30-rubym.md）からは、Ruby の AST を読める Lean のコード（`RubyM`、do 記法）に翻訳し、
   「評価器の結果 = その Lean のコードの結果」の一般の定理（`DenoteCorrect`）を使う。仕様はその Lean のコードについて証明する。
   意味論そのものは CRuby・Spinel バイナリとの差分テスト（CRuby・Spinel・意味論の差分テスト）で検証する。
   DSL（`GenFn` など）は人が書く言語ではなく、内部の中間表現として扱う。
2. **予備案: 意味論をオラクルにした Spinel のランダム差分テスト**
   Spinel サブセットで型が付くランダムプログラムを生成し、CRuby / Spinel / Lean 意味論で実行して比較・縮小・分類する。
3. **サイド: TLA+ のトレース検証**
   Ruby（Spinel のスレッドを含む）の並行処理の実行トレースを TLC で TLA+ 仕様と照合する gem。

## ディレクトリ構成（作っていく予定）

```
.
├── CLAUDE.md
├── Makefile                 # make check = すべての検査
├── lean/                    # Lake パッケージ（Mathlib には依存しない）
│   ├── lean-toolchain       # 固定したバージョン。勝手に上げない
│   ├── SpinelSem/Syntax.lean    # Spinel サブセットの AST
│   ├── SpinelSem/Eval.lean      # fuel 付き big-step 評価器（#eval で実行可能に保つ）
│   ├── SpinelSem/DSL.lean       # モデル記述用の小さな DSL
│   ├── SpinelSem/Codegen.lean   # DSL → Ruby AST
│   ├── SpinelSem/Correct.lean   # コード生成器と持ち上げの正しさの定理（主張は凍結。下記参照）
│   ├── SpinelSem/Lift.lean      # Ruby の AST → GenFn の持ち上げ（LiftProof.lean に正しさの証明）
│   ├── SpinelSem/FromRuby/      # tests/programs/*.rb の AST（harness/ruby_to_lean.rb の生成物。手で編集しない）
│   ├── SpinelSem/RubyExamples.lean  # 段階0: 持ち上げ経由の fib.rb、gcd.rb の定理（凍結済み）
│   ├── SpinelSem/RubyM.lean     # 段階1: Ruby の AST → 読める Lean のコード（RubyM）の翻訳 denote
│   ├── SpinelSem/DenoteProof.lean   # 評価器と翻訳の一致（denote_correct / runDenote_correct）
│   ├── SpinelSem/RubyMLemmas.lean   # 仕様を証明するための補題（while の不変条件など）
│   ├── SpinelSem/SimpAttr.lean  # simp の集合の宣言（仕様の証明でよく使う `rubym` と、生成物の等式 `Code.«m_eq»` が翻訳を開くのに使う `denote_unfold`）
│   ├── SpinelSem/StringLemmas.lean  # 段階2: String を使う仕様の証明の補題
│   ├── SpinelSem/ObjectLemmas.lean  # 段階3: 値オブジェクトを使う仕様の証明の補題
│   ├── SpinelSem/HeapLemmas.lean    # 段階4: ヒープ・配列・ブロックを使う仕様の証明の補題
│   ├── SpinelSem/YieldLemmas.lean   # 段階5: yield とブロックを渡すメソッドの仕様の証明の補題
│   ├── SpinelSem/FloatOps.lean      # 段階6: Float（Float.Model）の操作（Integer との正確な比較・to_i・to_s など）
│   ├── SpinelSem/FloatLemmas.lean   # 段階6: Float を使う仕様の証明の補題
│   ├── SpinelSem/BlockCtlLemmas.lean  # 段階7: block_given?・next・break の仕様の証明の補題
│   ├── SpinelSem/ProcLemmas.lean    # 段階8: Proc（とらえた変数・call・&blk）の仕様の証明の補題
│   ├── SpinelSem/FloatModLemmas.lean  # 段階9: Float の % と round(n) の仕様の証明の補題
│   ├── SpinelSem/LogicLemmas.lean   # 段階10: &&・||・!・case/when の仕様の証明の補題
│   ├── SpinelSem/RangeLemmas.lean   # 段階11: Range・範囲のパターン・until の仕様の証明の補題
│   ├── SpinelSem/ReturnLemmas.lean  # 段階12: メソッドからの return の仕様の証明の補題
│   ├── SpinelSem/FloorCeilLemmas.lean  # 段階13: Float の floor(n)・ceil(n) の仕様の証明の補題
│   ├── SpinelSem/BlockReturnLemmas.lean  # 段階14: ブロックの中の return・proc の break・Integer の桁数つきの丸めの補題
│   ├── SpinelSem/DoWhileLemmas.lean  # 段階15: begin ... end while / until の仕様の証明の補題（本体の直前に置く不変条件）
│   ├── SpinelSem/ProcReturnLemmas.lean  # 段階16: proc の return の行き先（呼び出しの印）の仕様の証明の補題
│   ├── SpinelSem/HashLemmas.lean    # 段階17: Hash（Integer・String のキー）を使う仕様の証明の補題（each の不変条件など）
│   ├── SpinelSem/EnumLemmas.lean    # 段階18: map・select・reject・sum の仕様の証明の補題（状態を変えないブロック）
│   ├── SpinelSem/FoldLemmas.lean    # 段階19: count・min・max・sort・inject の仕様の証明の補題（挿入ソートの性質・inject の畳み込み）
│   ├── SpinelSem/IndexLemmas.lean   # 段階20: each_with_index の仕様の証明の補題（添字つきの不変条件・途中で止まる形・添字つきの和）
│   ├── SpinelSem/ShowLemmas.lean    # 段階21: 配列と入れ子のコレクションの表示（to_s・inspect・puts）の仕様の証明の補題
│   ├── SpinelSem/BuiltinLemmas.lean # 段階34: よく使う組み込みメソッド（Array の <<・first・include?・join、String の split・upcase・reverse、Integer の even?・chr など）の補題
│   ├── SpinelSem/StrLitSimp.lean    # 段階34: 文字列リテラルどうしの等しさを決める simp の手続き（rubym に入れる。証明の項は decide）
│   ├── SpinelSem/BlockBuiltinLemmas.lean  # 段階35: ブロックつきの upto・downto・each_char・each_slice の補題（繰り返しの不変条件）
│   ├── SpinelSem/SymConstLemmas.lean # 段階38: Symbol・定数・多重代入の仕様の証明の補題
│   ├── SpinelSem/ExcLemmas.lean     # 段階39: 既定引数・is_a?・raise・rescue・ensure の仕様の証明の補題
│   ├── SpinelSem/RetryLemmas.lean   # 段階41: rescue の else・retry の仕様の証明の補題（rescueLoop）
│   ├── SpinelSem/StructLemmas.lean  # 段階41: Struct のメンバーの読み書きの補題
│   ├── SpinelSem/DataLemmas.lean    # 段階42: Data・Struct の new（ヒープの末尾にメンバーのフィールドを置く）の補題
│   ├── SpinelSem/ComparableLemmas.lean  # 段階43: include Comparable の clamp・between? と組み込みの <=> の補題
│   ├── SpinelSem/EnumerableLemmas.lean  # 段階44: include Enumerable の補題（each の高階の仕様 EachYields から sum・count・max）
│   ├── SpinelSem/EnumMoreLemmas.lean    # 段階45: 途中で止まりうる each の高階の仕様 EachStops と find の一般の仕様（enum_find_call）
│   ├── SpinelSem/BuiltinEnumLemmas.lean # 段階46: EachStops から any?・first・include? の一般の仕様（組み込みの Array・Range・Hash の Enumerable は Eval の builtinEnumTable）
│   ├── SpinelSem/FloatStepLemmas.lean   # 段階47: Float の step（ruby_float_step）の性質（終わりを越えない・回数の誤差の扱い）
│   ├── SpinelSem/BlockSplatLemmas.lean  # 段階48: 配列を分解して受け取る組み込みのブロック（blockO_splat）と String の配列の min・max・sort の補題
│   ├── SpinelSem/FormatOps.lean     # 段階49: format の書式の読み方と並べ方（%f は CRuby の BSD__dtoa のモード3の近道を Float.Model で写す）
│   ├── SpinelSem/FormatLemmas.lean  # 段階49: print（改行なしで書く）と format・String#% の仕様の証明の補題（stdout は書き出した文字列の列）
│   ├── SpinelSem/NumMixLemmas.lean  # 段階50: Integer と Float の混ざった配列の min・max・sort と、途中で止まる組み込みの Array#each（each_arr_stops）の補題
│   ├── SpinelSem/EnumNextLemmas.lean  # 段階52: 配列の each の Enumerator の next（i 番目を返す・最後で StopIteration）と loop の一般の仕様（段階56 で値を使う loop と StopIteration#result の loop_value）
│   ├── SpinelSem/RangeHashFindLemmas.lean  # 段階57: 組み込みの Range・Hash の find・any? の一般の仕様（Hash の %each_assoc の途中で止まる繰り返し each_assoc_stops）
│   ├── SpinelSem/PredIndexLemmas.lean  # 段階58: all?・none?・find_index の一般の仕様（include Enumerable の EachStops と、組み込みの Array・Range・Hash）
│   ├── SpinelSem/EwiEnumLemmas.lean    # 段階59: ブロックなしの each_with_index（配列・Range）の Enumerator の next・peek の前提（PackSeqR、値は新しい配列 [x, i]）
│   ├── SpinelSem/FindIndexValLemmas.lean  # 段階59: 値を渡す find_index(obj)（組み込みの Array）の一般の仕様
│   ├── SpinelSem/YieldProtocol.lean     # 値を順にブロックに渡す呼び出しの約束ごと（述語 ChunkYields・ChunkYieldsW・PackStopsW・ChunkStopsW・例外で抜けてよい ChunkStopsE（段階113）・ChunkErrW・ChunkErrStopsW・自分では終わらない PackUntilW と、述語どうしの関係、受け渡しの段 *_fwd・*_layer。docs/decisions/2026-12-04-yield-protocol.md）
│   ├── SpinelSem/ChunkModel.lean        # chunk の区切りのモデル（chunkRuns・特別なキーも扱う chunkRunsK・キーの種類 PlainKey・NormKey・ChunkKey・ReservedSym。意味論の評価によらない）
│   ├── SpinelSem/ChunkRunLemmas.lean    # chunk の区切りの中身の性質（つなぐと元の列・空でない・となりのキーは違う・区切りの中の要素とキー・区切りの数。意味論の評価によらない）
│   ├── SpinelSem/ChunkPLemmas.lean      # chunk の中心の繰り返し %chunk_p の一般の仕様（評価器を開くのは要素1つぶんの chunk_p_step と、終わり方の違う arr_chunk_p_stopsK・arr_chunk_p_errStopsK の 2 本。ほかの形はその系）
│   ├── SpinelSem/ChunkEachLemmas.lean   # 段階60: ブロックを覚える chunk の Enumerator（x.%chunk_e(pr)）の受け渡しの段（組の配列の %chunk_y・Enumerator の %each_pack・each。段ごとにメソッドを開く等式 *_unfold を示し、仕様は YieldProtocol の *_layer から出す。Enumerator の段 enumr_fwd_* は chunk_while・slice_when と共通）
│   ├── SpinelSem/SliceModel.lean        # chunk_while・slice_when の区切りのモデル（sliceRuns・sliceCut。意味論の評価によらない）
│   ├── SpinelSem/SliceEachLemmas.lean   # 段階61: ブロックを覚える chunk_while・slice_when の Enumerator の中心の繰り返し（arr_slice_p_stopsF_v）と受け渡しの段（each・%each_pack。Proc の値の真偽だけを使う _v 版と true / false の版。ほかの形は系）
│   ├── SpinelSem/SliceRunLemmas.lean    # 段階62: 区切りの中身の性質（区切りの中のとなりどうし AdjAll・元の列の連続した部分・区切りの極大性 sliceRuns_covers と両どなりで切れている sliceRuns_maximal・長さの最大 maxLen。意味論の評価によらない）
│   ├── SpinelSem/ChunkMapLemmas.lean    # 段階63: Enumerator の map の一般の仕様 enumr_map_yieldsW（正常に終わる形と例外で止まる形を 1 本で示す enumr_map_endW の系。ほかのメソッドも同じ形。docs/decisions/2026-12-04-proof-dedup.md。ブロックが決まった番地を書き換えてよい ChunkYieldsW を前提にする）と chunk の場合
│   ├── SpinelSem/EnumrSelectLemmas.lean # 段階64: Enumerator の to_a・select・reject の一般の仕様（enumr_select_yieldsW など）と chunk の場合（結果の配列の中身 RunsAtF）
│   ├── SpinelSem/SliceMapLemmas.lean    # 段階65: chunk_while・slice_when の Enumerator の map・select・reject・to_a（結果の配列の中身 SliceAtF）と Enumerator の filter_map の一般の仕様（enumr_filter_map_yieldsW）
│   ├── SpinelSem/PartitionLemmas.lean   # 段階66: Enumerator の partition と take_while（break で止まりうる %each_pack の形 PackStopsW を前提にする。配列・Range の each の Enumerator）の一般の仕様
│   ├── SpinelSem/DropWhileLemmas.lean   # 段階68: 組み込みの Array の take_while・drop_while（最後に切り出す %take・%drop）と Enumerator の drop_while の一般の仕様（配列・Range・chunk・slice_when の場合）
│   ├── SpinelSem/ChunkTakeWhileLemmas.lean  # 段階69: chunk・chunk_while・slice_when の Enumerator の take_while（ブロックの値が渡す値ごとに決まる場合の enumr_take_while_sel）
│   ├── SpinelSem/ChunkKeyLemmas.lean    # 段階70: chunk のキーが Symbol・nil・:_separator・:_alone の場合（区切り chunkRunsK、キー ChunkKey）の to_a・select・reject・map
│   ├── SpinelSem/RangeHashWhileLemmas.lean  # 段階71: 組み込みの Range・Hash の take_while・drop_while（Hash は組の配列の番地で言う HashPairs）と Range の find_index(obj) の一般の仕様
│   ├── SpinelSem/ChunkKeyWhileLemmas.lean   # 段階72: キーが Symbol・nil・:_separator・:_alone の chunk の Enumerator の partition・drop_while・take_while
│   ├── SpinelSem/ChunkReservedLemmas.lean   # 段階73: chunk のキーが _ で始まるほかの Symbol（ReservedSym）のときの RuntimeError: %each_pack が例外で止まるとき（ChunkErrW）の Enumerator の map の一般の仕様 enumr_map_errW と chunk の場合
│   ├── SpinelSem/ChunkKeyIndexLemmas.lean   # 段階74: Enumerator の each_with_index の一般の仕様とキーつき chunk の each_with_index・filter_map、予約 Symbol の例外を to_a・select・filter_map・partition へ（*_errW。段階87 でブロックの raise も含む ChunkStop の *_errG に一般化）
│   ├── SpinelSem/ArrayEqLemmas.lean     # 段階75: Array#==（別の番地の配列どうしを要素で比べる eqH）の性質と Hash の find_index([k, v]) の一般の仕様
│   ├── SpinelSem/ChunkErrMoreLemmas.lean  # 段階76: 予約 Symbol の例外を reject・each_with_index・take_while・drop_while へ（*_errW。段階87 で ChunkStop の *_errG に一般化）と chunk_while・slice_when の each_with_index
│   ├── SpinelSem/HashEqLemmas.lean      # 段階76: Hash#==（別の番地の Hash どうしを組で比べる eqH。既定値は比べない）の性質（HashSame）
│   ├── SpinelSem/ArrayIndexLemmas.lean  # 段階77: Array#index・delete・uniq・- の一般の仕様（index は find_index と同じ本体、uniq は はじめて出た要素の列 uniqL）
│   ├── SpinelSem/ShiftUniqLemmas.lean   # 段階78: Array#shift とブロックつきの uniq（uniqByL）・delete の一般の仕様（段階88 で状態を変えるブロックの uniq の arr_uniq_blk_inv と uniqKeysL、段階91 でブロック1回ぶんの共通の段 uniq_blk_step）
│   ├── SpinelSem/UniqEnumLemmas.lean    # 段階91: 状態を変えるブロックを渡す Range・Hash・include Enumerable の uniq の一般の仕様（ブロックが状態を変えてよい each の約束 EachYieldsW。段階92 でブロックが受け手を書き換える hash_uniq_blk_end・EachYieldsMW）
│   ├── SpinelSem/UniqPlainLemmas.lean   # 段階93: ブロックなしの Range・Hash・include Enumerable の uniq の一般の仕様と、配列のインスタンス変数に任せる each の EachYieldsMW（each_ivar_arr_yieldsMW）
│   ├── SpinelSem/TallyGroupLemmas.lean  # 段階94: Float のキーの tally・group_by の一般の仕様（eql? で比べる。tally の表 tallyEql、group_by の結果のヒープ groupHeap。tally の本体の1回 tally_step）
│   ├── SpinelSem/GroupTallyEnumLemmas.lean  # 段階95: 状態を変えるブロックの group_by（Array・Range・include Enumerable）と Range・include Enumerable の tally（本体の1回 group_blk_step、結果 GroupAt。段階96 で受け手の配列を書き換える arr_group_by_blk_mut_inv）
│   ├── SpinelSem/GroupHashLemmas.lean   # 段階96: 状態を変えるブロックの Hash の group_by（受け手の Hash も書き換えうる hash_group_by_blk_mut_inv。値の配列の中身は組の配列の番地の列 PairsAt）
│   ├── SpinelSem/FloatRangeLemmas.lean  # 段階97: Float の Range（Value.frange）の include?・step の不変条件 frange_step_inv・終わりを越えない frange_step_le_end・繰り返すメソッドの TypeError
│   ├── SpinelSem/FloatRangeMoreLemmas.lean  # 段階98: Float の Range の残り（cover? に Range を渡す形の coverRangeR と従来の形の一致 coverRangeR_int、1..2.5 の each の不変条件 each_frange_inv）
│   ├── SpinelSem/EndlessRangeLemmas.lean  # 段階99: 1..2.5 の sum・count・size と、終わり・始まりのない Range（1.. と ..3）の cover?・each・first(n) の補題（first(n) は Range#first の本体 rangeFirstM）
│   ├── SpinelSem/RangeLastLemmas.lean   # 段階100: Integer の Range の first(n)（range_first_call）と、Range#last(n)（rb_int_range_last の写し rangeLastM。range_last_call・始まりのない beginless_last_call）の補題
│   ├── SpinelSem/ArrayFirstLastLemmas.lean  # 段階101: Array#first(n)・last(n) の一般の仕様（末尾の n 個 lastN と、first(n) と last(len - n) をつなぐと元の列）
│   ├── SpinelSem/FloatRangeLastLemmas.lean  # 段階102: 1..2.5 の to_a（frange_to_a_call）と last(n)（to_a の last(n)。frange_last_call）
│   ├── SpinelSem/EndlessIndexLemmas.lean    # 段階102: 自分では終わらない %each_pack（PackUntilW）の Enumerator の each_with_index（利用者のブロックの break で止まる）と終わりのない ArithmeticSequence の当てはめ
│   ├── SpinelSem/EndlessWithIndexLemmas.lean  # 段階103: 自分では終わらない %each_pack の Enumerator の with_index(o)（ブロックつき・ブロックなしの Enumerator の each）と first(0)（共通の繰り返しは EndlessIndexLemmas の wi_core_untilW）
│   ├── SpinelSem/MapWithIndexLemmas.lean  # 段階105・106: ブロックの値を集める map の Enumerator の with_index・each_with_index・each（値が添字で決まる PackMaps と、値の列を不変条件に入れてヒープの書き換えも許す PackMapsW。段階107 で値の数を前もって決めない PackMapsD と blockLoop_valsD）
│   ├── SpinelSem/MapMutLemmas.lean      # 段階107: 元の配列を書き換えるブロックを渡す Array#map（map_arr_valsD）と xs.map.with_index（PackMapsD の with_index の段 wi_core_mapsD・arr_map_with_index0D）
│   ├── SpinelSem/EnumSelfLemmas.lean    # 段階108: 終わりのある列の Enumerator の長さより大きい first(n)・take(n)（enumr_take_stopsW・ys.take n の当てはめ）。Enumerator 自身を書き換えるブロックの each は PartitionLemmas の arr_enum_chunkStopsW
│   ├── SpinelSem/EnumStopIterLemmas.lean  # 段階109: 配列の each の Enumerator の map で、ブロックが Enumerator 自身などを書き換えてよい形（enumr_arr_map_mut）。each のブロックが例外で抜ける形 arr_enum_chunkStopsE は PartitionLemmas、map の一般形 enumr_map_endWM は ChunkMapLemmas。段階110 で %each_pack の約束ごとを出す arr_enum_packYieldsW を切り出した。段階111 で受け手を問わない enumr_each_map_mut と Range の range_enum_packYieldsW（each の一般形 enum_chunkStopsE・EachStopsOn は PartitionLemmas）
│   ├── SpinelSem/EnumSelectMutLemmas.lean  # 段階110: 配列の each の Enumerator の select・reject・filter_map で、ブロックが Enumerator 自身などを書き換えてよい形（enumr_arr_select_mut など）。一般形 enumr_select_endWM・enumr_reject_endWM は EnumrSelectLemmas、enumr_filter_map_endWM は SliceMapLemmas。段階111 で受け手を問わない enumr_each_select_mut など（配列の形はその系、Range は range_enum_packYieldsW を渡す）
│   ├── SpinelSem/AseqSelfLemmas.lean    # 段階112: 終わりのある ArithmeticSequence の next（enumr_aseq_next・StopIteration の enumr_aseq_next_end）と、ブロックが Enumerator 自身を書き換えてよい %each_pack（aseq_enum_packYieldsW。前提 P つきの enumr_pack_*_mut に渡す）
│   ├── SpinelSem/MapExcLemmas.lean      # 段階113: ブロックが例外で抜けてよい Enumerator の map の一般の仕様 enumr_map_stopsE（%each_pack の約束ごと ChunkStopsE は YieldProtocol、ArithmeticSequence の形 aseq_enum_chunkStopsE は AseqSelfLemmas）と、配列・Range の arr_enum_stopsE・range_enum_stopsE
│   ├── SpinelSem/SelectExcLemmas.lean   # 段階114: ブロックが例外で抜けてよい Enumerator の select・reject・filter_map の一般の仕様（enumr_select_stopsE など。%each_pack は ChunkStopsE）
│   ├── SpinelSem/ReverseEachLemmas.lean   # 段階115: Array#reverse_each（CRuby の rb_ary_reverse_each の写し）の一般の仕様 arr_reverse_each_stopsE と、ブロックなしの reverse_each の Enumerator の %each_pack（rev_enum_chunkStopsE。enumr_map_stopsE などに渡す）
│   ├── SpinelSem/FloatEndlessStepLemmas.lean  # 段階103: Float の終わりのない step（float_step_inf_breaks。段階104 で前提を外した float_step_inf_breaks_fin と Integer の受け手の int_float_step_inf_breaks）
│   ├── SpinelSem/FloatFiniteLemmas.lean  # 段階104: |n| < 2^970 の整数を倍精度にした値は有限（intToFloat_isFinite・丸めの指数の上限 ofInt_bnd）と、終わりが無限大の step の回数は無限大（floatStepSize_infEnd）
│   ├── SpinelSem/TakeWhileErrLemmas.lean  # 段階78: 例外の前にブロックが偽を返して止まる take_while の一般の仕様（break と例外の両方で止まりうる ChunkErrStopsW を前提にする）と chunk の場合
│   ├── SpinelSem/UnshiftInsertLemmas.lean # 段階79: Array#unshift・insert（並びを崩さずに入れる insertSortedL）と Float を含む uniq・-・delete の補題
│   ├── SpinelSem/SliceErrLemmas.lean    # 段階80: chunk_while・slice_when のブロックが例外を起こす形の受け渡し（SliceProcErr・*_errStopsF_v・enumr_slice_map_err。中心の繰り返しの一般形は SliceEachLemmas の arr_slice_p_core）
│   ├── SpinelSem/RotateLemmas.lean      # 段階80: Array#rotate・rotate!（arrRotate の長さ・並べ替え・i 番目・重ねた回転・逆回転）の補題
│   ├── SpinelSem/AseqLemmas.lean        # 段階81: ブロックなしの step が返す ArithmeticSequence（内部の配列の %aseq_y・Enumerator の %each_pack・作る段 int_step_aseq・to_a・map。CRuby の長さの式 aseqIntSize と each の回数の一致 aseq_cond_iff）
│   ├── SpinelSem/AseqSizeLemmas.lean    # 段階82: ArithmeticSequence の size・last・last(n) が each の値の列と一致すること（CRuby の式 aseqIntSize・aseqIntLast、Spinel モードの前提 AseqSmall）と、Range の step で作る range_step_aseq
│   ├── SpinelSem/AseqSumLemmas.lean     # 段階83: Enumerator の sum の一般の仕様（enumr_sum_yieldsW）と ArithmeticSequence の sum（stepInts・和の公式 stepInts_sum_two）・引数1つのブロックの map（enumr_aseq_map_blk1）
│   ├── SpinelSem/EndlessStepLemmas.lean # 段階84: 終わりのない step（break で止まる inf_step_breaks）とキーワード引数の step（%step_kw は位置の引数の step と同じ）・ブロックつきの step の不変条件 step_inv
│   ├── SpinelSem/EndlessAseqLemmas.lean # 段階85: 終わりのない ArithmeticSequence の first(n)・next・peek（自分では終わらない %each_pack の約束ごと PackUntilW・PackSeqU を前提にした一般の仕様 enumr_first_untilW・enum_next_u の当てはめ）
│   ├── SpinelSem/EndlessTakeLemmas.lean # 段階86: Enumerator の find の一般の仕様 enumr_find_endW（PackStopsW と PackUntilW の2つの形）と、終わりのない ArithmeticSequence の find・take_while（take は EndlessAseqLemmas の enumr_take_untilW。chunk のブロックの例外は ChunkPLemmas の ChunkStop）
│   ├── SpinelSem/WhileBreakLemmas.lean  # 実証「to_s と to_i の往復」: break で抜ける while の不変条件の補題
│   ├── SpinelSem/BlockRunLemmas.lean    # 実証「Integer#times の裏づけ」: ブロックの本体がよく振る舞うこと（BlockRunOk）とその範囲（tame）
│   ├── SpinelSem/SpecSupport.lean   # 段階22: bin/spinelean が作る全体の出力の定理の補題（program_output_of_run。段階28・30 で文ごとの仕様 TopStep・TopCall・TopCallBlock、段階31 で入れ子の呼び出しの TopArgs・topStep_of_*）
│   ├── SpinelSem/PLemmas.lean       # 段階29: p（inspect を1行ずつ出して引数を返す）の仕様の証明の補題
│   ├── SpinelSem/Specs/         # Ruby のファイルごとの定理（harness/targets.txt の全対象。段階25 で既存の *Examples.lean を移した）
│   │                            #   見出し「メソッドの仕様」より上は bin/spinelean が作る生成部分（全体の出力の定理）、下は手で書き足す仕様
│   ├── SpinelSem/NoWhile.lean   # DSL から生成したプログラムは while を含まない
│   └── SpinelRun.lean       # 意味論を CLI として動かす（spinel-sem。harness から呼ぶ。証明の外）
├── bin/spinelean                # spinelean のコマンド（check・run・lean・add・spec・specs。docs/decisions/2026-12-01-balas-cli.md）
├── harness/                 # Ruby: Prism → JSON、CRuby/Spinel/Lean の実行と比較、ランダム差分テスト（縮小を含む）
│   ├── int_base_check.rb    # 実証「to_s と to_i の往復」の差分テスト（CRuby・Spinel・意味論と、組み込みの to_s(base)・to_i(base)）
│   ├── int_times_check.rb   # 実証「Integer#times の裏づけ」の差分テスト（int_times と組み込みの times）
│   ├── date_jd_check.rb     # 実証「暦の往復」の差分テスト（CRuby・Spinel・意味論と、CRuby の date ライブラリ）
│   ├── float_step_check.rb  # 段階47: Float の step のランダムな差分テスト（CRuby・Spinel・意味論）
│   ├── arith_seq_check.rb   # 段階81: ブロックなしの step（ArithmeticSequence）のランダムな差分テスト（CRuby・Spinel・意味論）
│   ├── upstream_check.rb    # Spinel の upstream（master）をビルドし、reports/ の下書きと tests/programs が直ったか・壊れたかを固定版と比べる（make upstream-check。make check には入れない。固定版は変えない）
│   ├── format_check.rb      # 段階49: format・String#%・print のランダムな差分テスト（CRuby・Spinel・意味論）
│   ├── coverage.rb          # Spinel のテストと CRuby の bootstraptest のうち、spinelean で拾える（読めて意味論の出力が期待どおり）件数を数える（make coverage。make check には入れない。結果は docs/coverage/）
│   ├── spinelean_hints.rb       # bin/spinelean が spinelean の Ruby の外を知らせるときの説明と書き換えの案（段階33）
│   ├── core_methods.rb      # CRuby の組み込みのクラスが持つメソッドの名前（harness/tables_check.rb --update の生成物。手で編集しない。ast.rb がレシーバなしの呼び出しの読み方を決めるのに使う）
│   ├── tables_check.rb      # ast.rb が写している表と core_methods.rb が、意味論・CRuby と一致するかの検査（make check の tables-check。docs/decisions/2026-12-04-receiverless-calls.md）
│   ├── implicit_calls_probe.rb   # Ruby が値に暗黙に問い合わせる名前（to_ary・each・size など）を CRuby で総当たりして実測する（tables-check が呼ぶ）
│   ├── implicit_calls_define.rb  # 上の補いの実験（候補の名前を全部 Object に定義して呼ばれたものを記録する。make check では流さない）
│   ├── implicit_calls_source.rb  # 上の名前の一覧の裏づけを CRuby のソースからも確かめる（ソースは環境にないので CRuby の版を上げたときに手で流す。docs/decisions/2026-12-04-top-def-names.md）
│   └── targets.txt          # 定理の対象にする Ruby ファイルとモジュール名（bin/spinelean add が足す。3列目の output-by-spec は全体の出力を手で証明する印）
├── tests/programs/          # 手書きのテストプログラム（Spinel のテスト由来のものは出典を明記）
├── tests/spinelean_survey/      # ふつうに書いた Ruby（harness/spinelean_survey.rb で spinelean の Ruby に通るかを調べる。rewritten/ は書き換えた版。段階33）
├── tla/                     # TLA+ 仕様とトレース検証 gem
├── reports/                 # Spinel への報告候補（下書きのみ。自動で issue を立てない）
├── docs/roadmap.md           # 今後の計画（目的は Spinel の文法要素の網羅。ライン L0〜L3 と、ラインを越えたら証明する実証の題材）
├── docs/coverage/           # harness/coverage.rb --update の生成物（拾えるプログラムの数と、拾えない理由の多い順）
├── docs/decisions/          # 設計判断の記録（1判断1ファイル、日付入り）
├── docs/trust-boundary.md   # 何が「証明済み / テスト済み / 信頼する基盤」かの一覧（主要定理・テストの方法・信頼する基盤）
├── docs/trust-boundary/     # 上の長い一覧: lemmas.md（段階ごとの補題と Specs の定理）、statement-history.md（主張の変更の記録）、semantics.md（意味論の段階ごとの範囲）
├── docs/spinelean-getting-started.md # はじめての spinelean の Ruby（ふつうの Ruby からの書き換え・まだ書けないもの。段階33）
├── docs/spinelean-spec-guide.md # メソッドの仕様の書き方（bin/spinelean add --by-spec が作るひな形の埋め方。段階27）
├── scripts/check-proofs.sh  # sorry・axiom などの検査
├── scripts/AxiomAudit.lean  # lean/SpinelSem/ の全定数の公理・axiom・implemented_by・opaque の検査と、凍結した主張のそれぞれに定理があることの検査（check-proofs.sh が呼ぶ。docs/decisions/2026-12-04-axiom-audit.md）
└── scripts/statement-diff.sh  # 定理の主張と定義が基準のコミット（既定は origin/main）から変わっていないかの照合。証明の書き直しやファイルの移動のあとに手で流す（StatementDump.lean が全定数の型と値のハッシュを書き出し、statement_diff.rb が比べる。2つのビルドが要るので make check には入れていない）
```

## 用語（2026-11-30 にユーザーが承認。詳細は docs/decisions/2026-11-30-terminology.md）

- **spinelean**: このツールの名前（2026-12-05 ユーザーが決定。Spinel ＋ Lean。旧名 spinel-proof・BalasRuby・bin/balas）
- **spinelean の Ruby**: 人が書いて証明の対象にする Ruby のサブセット（旧名 BalasRuby。言語の名前としては表に出さない。MicroSpinel / microSpinel とは呼ばない）
- **持ち上げ**: Ruby の AST から内部の中間表現（`GenFn`）を取り出すこと（`liftMethod` / `liftProgram`）
- **検証済みコード生成**: コード生成器の正しさを一度証明したもの（出力ごとに証明をつける方式ではない）
- **モデル（仕様）**: DSL で書いた Lean の関数だけを指す。Lean 上の Spinel サブセットの定義は **意味論** と呼ぶ
- **意味論の対象外**: 意味論が挙動を定めないもの（Lean の識別子 `outOfModel` はそのまま）
- **コード生成器**（Codegen: DSL → Ruby AST）と **プログラム生成器**（`harness/fuzz_gen.rb`）を区別する
- **CRuby・Spinel・意味論の差分テスト**: 比べる対象の数（3者・4者など）は書かない
- **テストプログラム集**（`tests/programs/`）、**ランダム差分テスト**（`harness/fuzz.rb`）、**テストケース縮小**（fuzz.rb の機能）
- **信頼する基盤**（TCB）と、定理の **前提条件**（`InRange` など）を区別する
- **整形式**（WF）、**分類キー**（分類名と例外クラスの組）、**保証レベル表**

## ツールの場所（クラウド環境の環境変数）

- `ELAN_HOME=/opt/elan` — `lean` / `lake` は `/usr/local/bin` から使える
- `CRUBY` — 差分テストの基準にする CRuby（例: `/opt/rubies/4.0.4/bin/ruby`）。システムの `ruby` とは別物
- `SPINEL` — 固定したリリースタグでビルドした Spinel（`/opt/spinel/bin/spinel`）。ランタイムとヘッダーも `/opt/spinel` 配下にある
- `TLA2TOOLS` — `tla2tools.jar` のパス（`java -cp "$TLA2TOOLS" tlc2.TLC ...`）

ツールが見つからない・動かないときは、代わりのもので済ませずに、何が足りないかを報告して止まること。
環境のセットアップスクリプトはスレッドからは変更できないので、修正案を提示して人間に依頼する。

## 完了の定義

- `make check` が通ること。最終メッセージに結果の要約行を貼る
- 定理を足しても一覧に並べる作業は要らない（`make check` の `proofs` が `lean/SpinelSem/` の全定数の公理を調べる。docs/decisions/2026-12-04-remove-checks-lean.md）
- 信頼する基盤が増えた・減ったら `docs/trust-boundary.md` を更新する（補題の一覧は `docs/trust-boundary/lemmas.md`、主張の変更の記録は `statement-history.md`、意味論の範囲は `semantics.md` に足す）

## 証明のルール（最重要・例外なし）

- `sorry`、`admit`、新しい `axiom` 宣言を main に入れない。`scripts/check-proofs.sh` で検査する
- 定理が依存してよい公理（`#print axioms` に出てよいもの）は `propext`、`Classical.choice`、`Quot.sound` だけ
- `native_decide` を使わない（コンパイラを信頼する基盤に加えてしまうため）
- 意味論やコード生成器の定義に `@[implemented_by]`、`@[extern]`、`unsafe` を使わない
- **定理の主張を弱めて証明を通さない。** `Correct.lean` の主要定理の主張は凍結扱い。
  - 弱める変更（前提を足す、結論を緩める、対象を狭める）は、PR 説明に「定理の主張の変更」節を作り、
    変更前後と理由を書いて人間の承認を待つ
  - 一般化・強化（既存の主張を系として含む主張を足す、結論を強める）は、既存の主張を消さずに系として残し、
    同じ節に変更前後と「既存の主張が系として従う」ことを書いて報告する。承認を待たなくてよい
  - 弱めか強めか判断に迷うときは、弱める変更として扱う（2026-11-30 にユーザーが承認した運用）
- 詰まったら、補題に分けて進捗を報告する。主張を変えて逃げない
- Mathlib などの依存を追加しない（追加したいときは理由を書いて承認を待つ）

## 意味論のルール

- まずは関数型のサブセットから始める: Integer、true/false、nil、ローカル変数、if/case、メソッド定義と再帰呼び出し
- ループ、破壊的変更、例外、ブロック、Struct/Array は、判断を `docs/decisions/` に記録してから段階的に足す
- Integer は意味論のパラメータにする:
  CRuby モード（多倍長）と Spinel モード（固定長、デフォルトではオーバーフローで例外）。
  「CRuby と Spinel で一致する」は値の範囲を前提条件として定理に明示する
- 評価器は実行可能に保つ。差分テストで CRuby / Spinel と突き合わせられることが意味論の正しさの根拠になる
- AST → Ruby ソースへの文字列化は証明の外。出力を Prism で再パースし、元の AST と一致するかを必ず検査する
- Ruby ソース → 意味論の AST（Prism・`harness/ast.rb`・`spinel-sem lean-src`）は証明の外で、信頼する基盤。
  定理の対象にする Ruby ファイルは `bin/spinelean add FILE.rb Module` で `harness/targets.txt` に足し、生成物 `lean/SpinelSem/FromRuby/*.lean` をコミットする。
  `make check`（`ruby-lean` と `spinelean-smoke` の `bin/spinelean specs`）が生成物・`Specs/<Module>.lean` の生成部分と Ruby ファイルの一致を検査する。
  Ruby ファイルを変えたら `make ruby-lean-update` と `bin/spinelean specs --update`
- 持ち上げは推測で近い形に直さない（例: `a > b` を `b < a` に読み替えると評価順が変わる）。中間表現にない形は `none` にする

## 差分テストのルール

- 比較するのは stdout、終了ステータス、例外クラス（メッセージは正規化してから）
- 不一致は自動で縮小し、「Spinel のバグ / 意図的な仕様差（README 記載）/ CRuby 固有の挙動 / 意味論の誤り」に分類する
- 生成したプログラムはこのリポジトリの作業ディレクトリ内でのみ実行する

## Spinel 本体（matz/spinel）との付き合い方

- Spinel のソースは変更しない。固定したコミットを使う
- **issue や PR を自動で立てない。** 報告候補は `reports/` に、CRuby では通り Spinel では失敗する最小の再現コードとして下書きする。
  提出は人間が判断する（重複をまとめ、少しずつ出す）
- Spinel 由来のテストを `tests/programs/` に取り込むときは出典（ファイルとコミット）を残す（MIT ライセンス）

## Git

- main から分岐し、スレッドごとに draft PR を1つ作る
- CI 設定、`lean-toolchain`、Spinel の固定コミットを変えるときは承認を待つ
- 識別子とコミットメッセージは英語、ドキュメントとコメントは日本語でもよい
- PR の説明・ドキュメント・コメントでは個人名を書かず「ユーザー」と書く（2026-12-01 ユーザーの依頼。PR 冒頭の必須の attribution 行は除く）
