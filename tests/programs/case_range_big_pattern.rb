# spinel-refuses: range-with-bignum-bound
# int64 の外を端にした範囲のパターン（段階11）。Spinel は Range の両端を int64 で持つのでコンパイルを断る
# （Lean の Spinel モードは、ふつうのリテラルと同じく意味論の対象外）
case 5
when 0..99999999999999999999 then puts "big"
end
