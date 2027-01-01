# ASCII でない詰め物の ljust・rjust（docs/decisions/2026-12-31-class-value-send.md）
%w[abc é].each do |s|
  %w[é xy éx].each do |pad|
    [0, 3, 4, 5, 6].each { |n| p s.ljust(n, pad), s.rjust(n, pad) }
  end
end
p "abc".ljust(3, "é").ascii_only?, "abc".ljust(4, "é").ascii_only?
p "abc".rjust(5, "hé"), "abc".ljust(5, "hé").size
