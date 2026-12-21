# Spinel の固定版を新しくする

## 決めたこと

差分テストの基準にする Spinel を、リリースタグ 2026.10.25（2814693f6）から upstream master の 3e1072e301
（`spinel --version` は 2026.11.29+11034）に上げる。ユーザーが決定カードで選んだ（2026-12-21）。

理由は、毎朝の upstream チェック（`make upstream-check`）で退行が0本になり、下書き 196 件のうち 129 件が直ったから。
固定版のままだと、直ったバグを `# spinel-bug:` などの印で「まだバグ」として守り続けることになる。

## tests/programs の印の合わせ方

新しい Spinel で `make check` を流すと、印どおりにならなかったもの（STALE）と、意味論が追いつかないもの（MISMATCH）が出た。

- **直ったもの（135 本）**: Spinel の結果が CRuby と一致したので、`spinel-bug`・`spinel-refuses`・`known-diff` の印を外した（回帰テストとしては残す）
- **断り方が変わったもの（`spinel-refuses`）**: 以前はコンパイルを断っていたが、いまはコンパイルが通り、実行時に
  `NoMethodError`（Enumerator の `reverse_each`・`uniq` など）か `NotImplementedError` で落ちるものがある。`harness/compare.rb` は
  この2つの例外も「Spinel がそのプログラムを動かせない」とみなす
- **直ったが、意味論の Spinel モードが対象外にしているもの（7 本）**: `# lean-out-of-model: spinel` の印に替えた
  （float_pow_spinel_bugs・float_round_neg_zero・int_round_digits_big・int_round_digits_overflow・opassign_promoted_index・range_sum_huge・spinel_bug_range_size_infinity）
- **一部だけ直ったもの**
  - `enumerator_chain_more.rb`: ブロックなしの `map` の Enumerator は動くようになったが、`push` のあとの `size` が作った時点の値（CRuby は live）。
    `spinel-bug: 2026-12-07-enumerator-size-snapshot` の印に替えた
  - `float_rational_int64.rb`: `1.0e20.denominator` を 1 で返すようになった（numerator は RangeError のまま）。
    意味論の Spinel モードは denominator も RangeError なので、denominator の行を外した
  - `float_pow_zero_nan.rb`: `0 ** NaN` が 0.0 になった。意味論の Spinel モードは NaN のままなので、その行を外した
  - `struct_to_h_block_errors.rb`: コンパイルは通るが、TypeError のメッセージの型名が `NilClass`（CRuby は `nil`）。その行はクラスだけ見る
  - `spinel_bug_const_divisor.rb`: 定数畳み込みのラップは直り、Spinel も Lean も RangeError。`known-diff: spinel-int64-overflow` に替えた
- fuzz.rb の `KNOWN_BUGS`・`COMPILE_BUGS` は、直ったバグの書き換えも残した（一致しなければ使われないだけ）

## 意味論は変えていない

Lean のコードと定理は変えていない。意味論の Spinel モードが固定版（2814693f6）のまま新しい Spinel とずれる所は次の宿題:

- `Integer ** Float` の `0 ** NaN`（Spinel モードは NaN、新しい Spinel は 0.0）
- `Float#denominator`（分子が int64 の外の Float。Spinel モードは RangeError、新しい Spinel は 1）
- `Integer#gcd`（int64 の最小値が受け手か引数。Spinel モードは RangeError、新しい Spinel は CRuby と同じ値）

この3つは `harness/float_more_check.rb`・`harness/int_arrays_check.rb` が Spinel と比べないようにした。

## 環境・CI への依頼

- クラウド環境のセットアップスクリプト（`SPINEL_REV`）と `.github/workflows/check.yml` の `SPINEL_REV` は、承認が要るのでこの変更では触っていない。
  セットアップスクリプトの `SPINEL_REV` をコミット `3e1072e301b87ae93cac708475462d685ee1f0e3` に、check.yml の `SPINEL_REV` を同じ値に変える
