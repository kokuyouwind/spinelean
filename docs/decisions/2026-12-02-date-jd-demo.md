# 実証: 暦の往復（2026-12-02）

docs/roadmap.md の「L0 で（いつでも始められる）」の実証のうち、暦の計算を行った。これで L0 の実証の 3 つ（`to_s`・`to_i`、`times`、暦）が済んだ。
サブセットへの機能追加はしていない。

## 何をしたか

- `tests/programs/date_jd.rb` に、Spinel の `packages/date/date/core.rb`（commit 2814693f6、MIT ライセンス。ruby/date の pure Ruby 版、
  Feature #21264）のグレゴリオ暦の計算を BalasRuby で写した。写したのは `internal_gregorian_leap?`・`days_in_month_gregorian`・
  `internal_valid_civil?`（グレゴリオ暦の枝）・`gregorian_to_jd`・`jd_to_gregorian`。変えたところ:
  - `class << self` の中のメソッドを、トップレベルのメソッドにした（名前の `internal_` と `_gregorian` を外した）
  - `days_in_month` の定数 `DAYS_IN_MONTH_GREGORIAN[m]`（定数は L1）を `case/when` にした（1〜12 の月で同じ値）
  - `valid_civil?` はグレゴリオ暦の枝だけにした。元の `is_a?(Numeric)`・`to_i`（L1）、負の月・日（末尾から数える）、改暦の境目 `sg` は扱わない。
    true / false を返す（元は通日か nil）
  - `jd_to_gregorian` の `x.div(n)` を `x / n` にした（Integer どうしでは同じ床除算）
  - 往復を確かめる `jd_roundtrip(jd)`・`civil_roundtrip(y, m, d)` を足した（元にはない）
- `lean/SpinelSem/Specs/DateJd.lean` で、Ruby のメソッドと同じ式の Lean の仕様（`leapB`・`dim`・`Valid`・`g2jd`・`jd2g`）を決めて、
  1. 仕様の上で往復を示した。`g2jd_jd2g`: **どんな整数の通日でも** 通日 → 年月日 → 通日 が元に戻る。`jd2g_g2jd`: **有効な年月日なら**
     年月日 → 通日 → 年月日 が元に戻る。`jd2g_valid`: 通日から作った年月日は有効（2 月 29 日になるのはうるう年だけ）
  2. Ruby のメソッドを意味論で評価した結果が仕様どおりであることを示した（`leap_call`・`days_call`・`valid_call`・`g2jd_call`・`jd2g_call`）
  3. 合わせて、`jd_roundtrip(jd)` は jd を返す（`jd_roundtrip_call`）、`civil_roundtrip(y, m, d)` は有効な年月日なら `[y, m, d]` の配列を返す
     （`civil_roundtrip_call`）、`jd_roundtrip(jd)` を `puts` するプログラムは jd を出力する（`jd_roundtrip_rb`）
- `harness/date_jd_check.rb`（`make check` の `date-jd-check`）で、ランダムな通日と年月日について、CRuby・Spinel・意味論（両モード）の一致と、
  CRuby の date ライブラリ（C で書かれた本物の `Date`）との一致を確かめる。

## 決めたこと

- **往復の証明は段ごとに分けた**: 見積もりのとおり omega 1 回では通らなかった。Lean の omega は割り算の商を新しい変数にして解くが、
  整数の解の探索が完全ではない（「影」の場合分けをしない）ので、割り算が入れ子になると反例らしきものを返して止まる。そこで、
  - 通日 → 年月日 → 通日（`g2jd_parts`）: `jd2g` の途中の値に名前をつけ、c（100 年の中の日、0〜36524）・d（100 年の中の年、0〜99）・
    e（年の中の日、0〜365）・m（3 月始まりの月、0〜11）の範囲を一段ずつ示し、m で 12 通りに分けて月の表の値（`monthK`）を合わせる
  - 年月日 → 通日 → 年月日（`g2jd_march_roundtrip`）: 3 月始まりの年を 100 年の数 b と余り q に分け、
    「通日 + 32044 = 36524 b + b / 4 + (1461 q / 4 + 年の中の日)」と書けることを示して、`jd2g` の割り算が段ごとに b・q・月を取り出すことを確かめる。
    年の中の日が 365（2 月 29 日）になる場合だけ、うるう年の条件（q % 4 = 3、q = 99 なら b % 4 = 3）が要る
  - omega が解けなかったところには、`146097 * b / 4 = 36524 * b + b / 4` のような商の言い換えを1行ずつ渡した
- **Ruby のメソッドの証明では、途中の値に名前をつけて simp に書き換えさせた**: `jd_to_gregorian` の本体を simp でそのまま計算すると、
  途中の値の式が入れ子で大きくなり、simp の上限に当たった。`a = jd + 32044` などの等式を逆向きに simp に渡すと、式が名前のまま進む。
- **Spinel モードの前提**: 途中の値が int64 に収まるように、`jd_to_gregorian`・`jd_roundtrip` では |jd| ≤ 10^15、`gregorian_to_jd` では
  年・月・日の絶対値 ≤ 10^13、`civil_roundtrip` では |y| ≤ 10^12 を前提にした（グレゴリオ暦の年として十分広い）。CRuby モードでは前提なし。
- **全体の出力の定理の補題**: `jd_roundtrip` は途中で年月日の配列をヒープに作るので、状態を変えない呼び出しを前提にする
  `callsProgram_correct` が使えない。ヒープを変えてもよい版 `callsProgram_correct_heap` を `Specs/DateJd.lean` に置いた。
  ほかの実証で要るようになったら `SpecSupport.lean` に移す。

## 測った量

`Specs/DateJd.lean` の手で書いた部分は約 500 行（見積もりは中〜高・約 400〜600 行）。
そのうち往復の数学の部分が約 200 行、Ruby のメソッドの仕様が約 200 行、全体の出力の定理と補題が約 100 行。
`jd2g_call` は Lean の確認に 40 秒くらいかかる（ファイル全体で約 60 秒）。

## 差分テストで見たこと

Spinel・意味論とも CRuby と一致し、Ruby の版は CRuby の `Date`（`Date::GREGORIAN`）とも一致した（シード 7 の 1,000 組で比較 4,543 個）。
Spinel のバグは見つからなかった。

## 次

- 改暦の境目 `sg` を扱う `civil_to_jd`・`jd_to_julian`（ユリウス暦）も同じ形で証明できる。`Float::INFINITY` を `sg` に使う枝は Float と Integer の比較になる
- 定数（L1）が入ったら、`DAYS_IN_MONTH_GREGORIAN[m]` をそのまま写せる
- `callsProgram_correct_heap` を `SpecSupport.lean` に移し、`bin/balas` の `--by-spec` のひな形でも使えるようにする
