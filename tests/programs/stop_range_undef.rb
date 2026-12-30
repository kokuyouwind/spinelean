# 式の中でなくす Range#each（docs/decisions/2026-12-30-block-and-file-stops.md）

class Range
  def each
    yield 9
  end
end

p (1..3).to_a
begin
  p((1..3).count(begin
    class Range
      undef each
    end
    9
  end))
rescue NoMethodError => err
  p err.name
end
