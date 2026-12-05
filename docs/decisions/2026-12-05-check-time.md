# make check の所要時間（2026-12-05）

段階103 で `make check` 全体がツールの時間制限（30分）を超え、spinelean-smoke の途中で止まった。
スレッドを新しく開いた直後（`lake build` が空）の時間を対象ごとに測った。

| 対象 | 所要時間（4コア） |
| --- | --- |
| lean（`lake build`、キャッシュなし） | 約15分 |
| harness（compare.rb） | 536秒 → 132秒（下記） |
| spinelean-smoke | 約370秒（うち spinelean_add_check が約300秒、locate_check が44秒、specs が30秒） |
| ほかの対象の合計 | 約2分 |

## 直したこと

`harness/compare.rb` は 324 個のプログラムを1つずつ、CRuby・Spinel・意味論（2モード）で実行していた。
プログラムごとの実行は互いに独立なので、`JOBS`（既定は CPU の数）本のスレッドで並列に流し、出力は元の順に出す。
1回の出力と最後の集計行は並列化の前後で一致した。

## 変えなかったこと

- 検査の範囲は減らしていない。
- `spinelean_add_check.rb` は共有のファイル（`harness/targets.txt` と `lean/SpinelSem/`）を書き換えて戻すので、並列にできない。
  ここがさらに伸びたら、作業用のコピーで流す形に直す。
- `locate_check.rb` は元から4本で並列。

## 環境

クラウド環境の `/opt/tla` が空で、`TLA2TOOLS` が指す jar がなかった（`tla-smoke` が失敗する）。
`tla/vendor/tla2tools.jar` を `TLA2TOOLS` に指定すれば通る。環境のセットアップスクリプトの確認が必要。

## Makefile の組み分け

`make check` は lean のあと、重い検査を2組に分けて並べて流す（`make -j2`、出力は `-O` で対象ごとにまとめる）。

- check-diff: harness・gen-check・float 系・format-check・fuzz-smoke・int/date 系・spinelean-smoke-ro（locate_check など）。ビルド済みの spinel-sem と tests/ だけを読む
- check-add: spinelean-add-check（lean/ と harness/targets.txt を書き換えて戻す）

この2組が終わってから check-static（proofs・tables-check・ruby-lean・spinelean-specs・tla-smoke・reports-check）を流す。
ソースを読む検査が add の一時的な書き換えと重ならないようにするため。個別の `make <対象>` は従来どおり使える。
`spinelean-smoke` は spinelean-smoke-ro・spinelean-specs・spinelean-add-check をまとめた別名として残した。

## 結果（4コア）

- `lake build` がない状態からの `make check` 全体: 27分57秒（compare.rb の並列化だけ）
- `lake build` 済みでの `make check`: 約13分 → 10分22秒（組み分けのあと）。`lake build` がない状態からだと約25分半の見込み
