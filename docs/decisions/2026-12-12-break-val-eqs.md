# all?・any?・none?・count の値の証明を等式 _none・_hit・_brk で短くする（2026-12-12）

## 背景

docs/decisions/2026-12-11-arr-range-slice-cons-wi-none-all.md で、`all?`・`any?`・`none?`・`count` を利用者の `break` で抜ける仕様の値を
`breakPredVal`・`breakCntVal` にまとめた。主張はそろったが、それより前に書いた証明は、場合ごとに値の等式を `have hval : breakPredVal …（主張と
同じ長い式）= … := by rw [breakPredVal]; erw [firstStopVal_of_some … (by simp [仕様ごとの Stop 定義]; omega)]; simp […]` と書き直していた。
同じ形が 12 個のファイルに 75 か所あった。新しい仕様は `rw [breakPredVal_none hJn]` のように等式を直接使えていた。

窓・区切りの組み合わせを1つずつ埋める仕様は、段階239 でほぼ出そろった。次の題材に移る前に、古い証明をこの形にそろえる。

## 決めたこと

意味論・主張は変えていない。証明だけを書き換えた。

- `breakCntVal` に等式 `breakCntVal_none`・`breakCntVal_brk` を足した（`Specs.ArrHashSliceConsCountIndexBreak`）
- `have hval : breakPredVal … = v := …` と、その後の `rw [hval]` を、`rw [breakPredVal_none h]`・`rw [breakPredVal_hit hi hpre hb hh]`・
  `rw [breakPredVal_brk hi hpre hb]` の1行にした。`breakCntVal` も同じ（`rw [breakCntVal, firstStopVal_of_none …]` の形も等式に）
- 不変条件の `hpre` は仕様ごとの Stop 定義（`gtGeStop` など）で書いたままでよい。`breakPredVal_hit` の `hpre` は
  `(brk j || hit j) = false` の形だが、Stop 定義はその形に展開されるので、`rw` の項の中でそのまま通る
- `hb`・`hh` は、もとの証明の `simp [hgt]` の仮定を `(by simpa using hgt)` に、残りを `(by simp; omega)` にした

書き換えは一度きりのスクリプト（`have hval` の行を読んで、`by` の中身から `_hit`・`_brk` の引数を作り、次の `rw [hval` に入れる）で行った。
`break` の値が真偽値（`break false` など）のときに `_hit` と取り違えた1か所だけ手で直した。Stop 定義は不変条件で使うので残した。

## 結果

12 個のファイルで 75 個の `have hval` を消し、合わせて約 150 行短くなった。`firstStopVal_of_none`・`firstStopVal_of_some` を仕様の証明から
直接呼ぶところはなくなった（等式の補題の中だけ）。

## まだ残っているもの

`Specs.HashEwoPredRaise`・`Specs.HashEwoAnyBreak` の `anyRaiseVal`、`Specs.EnumrAllNoneBreak` の `noneBreakVal` は、添字ではなく
Hash の組の列 `ps` の `find?` で書いた値で、`breakPredVal` の形ではない。組の列で言う同じ形の定義を作れば同じように短くなるが、主張の書き換えになるので
別の段階にする。
