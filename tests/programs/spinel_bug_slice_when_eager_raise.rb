# spinel-bug: reports/2026-12-04-slice-when-eager-raise.md
# 段階80: slice_when のブロックが例外を起こすと、CRuby はそれまでに閉じた区切りを each のブロックに渡してから止まる。
# Spinel は区切りを先に全部作るので、何も渡さずに止まる
begin
  [1, 2, 0, 3, -1].slice_when { |a, b|
    raise ArgumentError, "negative" if b < 0
    b < a
  }.each { |r| p r }
rescue ArgumentError => e
  puts e.message
end
