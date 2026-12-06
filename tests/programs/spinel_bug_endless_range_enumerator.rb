# spinel-bug: reports/2026-12-07-endless-range-enumerator.md
# 段階123: 終わりのない Range のブロックなしの each_slice の size は Infinity、map は Enumerator を返す。
# 始まりのない Range のブロックなしの each は Enumerator を作り、TypeError は size を呼んだときに出る。
# Spinel は each_slice の size が nil、map が NoMethodError、(..5).each を作るときに TypeError（T29）
p (1..).each_slice(2).size
e = (..5).each
p :made
begin
  p e.size
rescue TypeError => ex
  p ex.message
end
p (1..).map.size
