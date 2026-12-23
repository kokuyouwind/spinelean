# make check の組み分け: CPU を1つしか使わない検査を同時に流す（2026-12-23）

`make check` は差分テスト（check-diff）を1つずつ流していた。約 50 個の検査のほとんどは CPU を1つしか使わないので、4コアの環境では3つが空いていた。

## 決めたこと

- 検査を、CPU の使い方で2組に分ける。
  - `check-diff`・`check-static`: CPU を1つしか使わない検査。`CHECK_JOBS` 本（既定は CPU の数）を同時に流す。
  - `check-multi`: 自分で CPU の数だけ並べて流す検査（compare.rb・utf8-check・fuzz-smoke・spinelean-add-check など）。1つずつ流す。
    重ねて流すと1つの実行が遅くなり、時間切れのある検査（fuzz-smoke・exc-cause-check）が落ちることがあるため。
- `check-static`（ソースを読む検査）を最後に分けて流すのをやめた。分けていたのは `spinelean-add-check` がリポジトリのファイルを書き換えていた
  ためで、作業用のコピーで流すようになってから（docs/decisions/2026-12-08-add-check-parallel.md）は理由がない。
- `bin/spinelean specs` に対象のモジュール名を渡せるようにし、`spinelean-add-check` の場面は自分が足した対象だけを見る。
  これまでは場面ごとに全対象（346 件、約 50 秒の CPU 時間）を作り直して比べていて、`spinelean-specs` と同じ確認を9回くり返していた。
  場面 `plain_add` だけは全対象を見る（add がほかの対象をずらさないことの確認）。

検査の数、件数、種、比べ方は変えていない。新しい検査は、自分で並べて流さないなら `check-diff` か `check-static` に足す。
