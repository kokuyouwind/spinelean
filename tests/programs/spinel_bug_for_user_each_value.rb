# spinel-bug: reports/2026-12-07-for-user-each-value.md
# ユーザー定義の each を回す for の値が、Spinel では each の値でなく渡された値の配列になる（CRuby は :done）
class Box
  def each
    yield 1
    yield 2
    :done
  end
end

p(Box.new.each { |b| b })
r = for b in Box.new do end
p r
