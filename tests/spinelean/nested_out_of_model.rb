# bin/spinelean check の確認用（make check の spinelean-smoke。段階24）。
# メソッドから呼んだメソッドの、ブロックの中で意味論の対象外になる（NaN どうしの ==。段階75 までは違う配列どうしの == の例だった）。
# check は止まった行と、そこまでの呼び出しの並び（ブロック ← メソッド ← メソッド ← トップレベル）を知らせる
def include_row?(rows, row)
  found = false
  rows.each do |r|
    found = true if r == row
  end
  found
end

def check_rows(rows)
  puts rows.size
  include_row?(rows, rows[0])
end

puts check_rows([[0.0 / 0.0], [0.0 / 0.0]])
