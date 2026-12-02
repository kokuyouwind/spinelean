# 実証: Integer#to_s(base) と String#to_i(base) の往復（2026-12-02）

docs/roadmap.md の「L0 で（いつでも始められる）」の実証のうち、`to_s(base)` と `to_i(base)` を行った。サブセットへの機能追加はしていない。

## 何をしたか

- `tests/programs/int_base.rb` に、Spinel では C で書かれている（`lib/sp_cold.c`・`lib/sp_core.c`）基数つきの文字列化と解析を
  BalasRuby で書いた。写したものではなく、Ruby で書き直したもの。組み込みクラスを開く形（L1）は使わず、受け手を第1引数にした関数にした。
  - `int_to_s(n, base)`: 再帰の `nat_to_s` で 0 以上の値の表記を作り、負なら `-` をつける
  - `str_to_i(s, base)`: `skip_spaces`（先頭の空白）→ 符号 → `read_digits`（数字の並び。数字の間の `_` は1つだけ読み飛ばす、それ以外の文字で `break`）
  - `roundtrip(n, base)` = `str_to_i(int_to_s(n, base), base)`
- `lean/SpinelSem/Specs/IntBase.lean` で、メソッドごとに Lean の仕様を決めて、意味論で評価した結果がその仕様どおりであることを証明し（`*_call`）、
  仕様の上で往復を示した（`strToIB_intToS`）。二つを合わせて **`roundtrip_call`・`roundtrip_rb`**:
  2 ≤ base ≤ 36 なら `str_to_i(int_to_s(n, base), base)` は n（CRuby モードではどんな n でも、Spinel モードでは |n| ≤ int64Max）。
  ほかに、`to_s` の結果は base の数字だけ（`natToS_digits`）、先頭に 0 がない（`natToS_head`）、10 進の `strToIB` は意味論の組み込みの
  `String#to_i` と同じ値（`strToIB_ten`。`0d` の接頭辞を除く）。
- `read_digits` の while は `break` で抜けるので、`lean/SpinelSem/WhileBreakLemmas.lean` に `break` を含む while の不変条件の補題
  （`whileLoop_of_inv_brk`・`whileM_inv_brk_eq`）を足した。
- `harness/int_base_check.rb`（`make check` の `int-base-check`）で、ランダムな整数・基数・文字列について、
  CRuby・Spinel・意味論（両モード）の一致と、CRuby・Spinel で Ruby の版と組み込みの `to_s(base)`・`to_i(base)` の一致を確かめる。

## 決めたこと

- **Ruby のメソッドを分けた**: 最初は `str_to_i` を1つのメソッド（while 2つと if）で書いたが、証明の都合で `skip_spaces`・`read_digits` に分けた。
  分けても Ruby として自然で、メソッドごとの仕様がそのまま読める。
- **`break` を使う形のまま証明した**: `break` を避けて `i = s.length` で抜ける書き方にもできたが、Ruby としては `break` のほうが自然なので、
  補題を足した。
- **接頭辞（0x・0b・0o・0d）は読まない**: 組み込みの `to_i(16)` は `"0x1f"` を 31 と読むが、ここでは 0。往復には関係しないので、
  仕様にも差分テストにも入れず、ファイルの先頭に書いた。base が 2〜36 でないときの ArgumentError も確かめない（`raise` は L1）。
- **Spinel モードの前提**: n = int64Min では `-n` があふれるので、|n| ≤ int64Max を前提にした。`str_to_i` は、読んだ値と文字列の長さが
  int64 に収まることを前提にした（途中の値は読んだ値以下）。

## 測った量

`Specs/IntBase.lean` の手で書いた部分は約 800 行（見積もりは中・約 400 行）。見積もりより多かったのは、
文字の比較（`space?` の `||` の6つ、`digit_value` の範囲の3つ）と `break` を含む while の場合分けのため。

## 次

- Spinel の C の実装をこの Ruby の版に置き換える提案は、`reports/` の下書きにするか、ユーザーが決める（今の `reports/` はバグの一覧の形なので、まだ足していない）
- 接頭辞を読む版にすると組み込みとそのまま比べられる（L0 のままで書ける）
