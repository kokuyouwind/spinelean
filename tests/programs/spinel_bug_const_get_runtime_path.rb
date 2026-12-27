# spinel-bug: reports/2026-12-27-const-get-runtime-path.md
# 動くときに決まる `::` でつないだ名前と、名前でない値の const_get（docs/decisions/2026-12-27-constant-lookups.md）
class Stock
  class Bin
    SIZE = 4
  end
end

def look(n)
  p Stock.const_get(n)
rescue NameError, TypeError => e
  puts "#{e.class}: #{e.message}"
end

look("Bin::SIZE")
look("Bin::NONE")
look(nil)
look(1)
look([:SIZE])
