# 0 でない Integer を倍精度にした値は 0 にならない（2026-12-11）

## 背景

docs/decisions/2026-12-11-inf-range-step.md では、幅が Integer の `(a..INF).step(d)` の仕様で、倍精度にした幅が正（負）の有限の値
なこと（`PosStep (intToFloat d)`・`NegStep (intToFloat d)`）を前提にした。0 でない Integer を倍精度にすると 0 にならないことの
一般の補題がなかったため。

また段階209 で、Spinel が「`{}` と中身のある Hash を同じメソッドに渡すと NoMethodError」になる形を見たが、切り分けていなかった。

## 決めたこと

- `Float.Model.ofInt` の丸め（`round`）を直接たどり、正の整数の丸めの結果は、仮数が 2^52 以上 2^53 未満で指数が -52 以上の
  有限の値になることを示す（`round_pos_normal`）。この形の値は `pack` しても正規化数のまま詰められ、`unpack` すると同じ符号の
  有限の値に戻る（`pack_normal_unpack`。有限なことは `ofInt_isFinite_lim` から）。
- これで `0 < d < 2^1024 - 2^970` なら `PosStep (intToFloat d)`、`d < 0` で `|d| < 2^1024 - 2^970` なら `NegStep (intToFloat d)`
  （`posStep_intToFloat`・`negStep_intToFloat`）。
- 既存の仕様 `first_over_call`・`first_over_excl_call`・`first_under_call` は主張を変えずに残し、前提を `0 < d`（`d < 0`）と大きさの
  上限で書いた系 `*_call_int` を足す。
- 意味論は変えない。

## Spinel の差

`{}` の NoMethodError は、メソッドも中身のある Hash も要らず、`h = {}` のキーの型が `each_slice`・`each_cons` の区切りから取った
キーへの代入でしか決まらないと起きる（`h = {}; h.each_slice(2) { |s| h[s[0][0]] = 1 }; p h`）。CRuby は `{}` を表示する。
固定版（2814693f6）でも upstream（2026-12-11 の master b334dee3b）でも同じ。中身のある Hash、定数のキー、`each_with_index`・`each` では
起きない。下書きを非公開 Artifact「Spinel バグ報告の下書き」に足し（reports/2026-12-11-empty-hash-slice-key-nomethod.md、束 T6）、
回帰のテスト `tests/programs/spinel_bug_empty_hash_slice_key.rb` を足した。
