# spinel-bug: reports/2026-12-04-arith-seq-array.md
# 段階113: 先に1つ next した ArithmeticSequence を map で回し、ブロックの中の同じ列の next が最後の回で StopIteration を起こす形
# （docs/decisions/2026-12-06-map-exc.md）。i 回目のブロックの e.next は i + 1 番目の値を返すので、t には隣どうしの差（幅）が
# 足されていく。最後の回の e.next が StopIteration を起こすと map もその例外で止まり、rescue に来る。
# Spinel はこの列を配列として作るので、配列にない next の値を足し算に使うところで C のコンパイルが失敗する（T25）

# 隣どうしの差の和（列の長さを L として、L が 1 以上なら (L - 1) * s、空の列なら 0）
def aseq_gap_sum(a, b, s)
  e = a.step(b, s)
  t = 0
  begin
    e.next
    e.map { |x| t += e.next - x }
  rescue StopIteration
  end
  t
end

p aseq_gap_sum(1, 10, 3)
p aseq_gap_sum(10, -5, -4)
p aseq_gap_sum(3, 3, 1)
p aseq_gap_sum(5, 1, 1)
