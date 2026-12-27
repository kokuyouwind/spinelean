# 開いたクラスが持たない組み込みの名前（docs/decisions/2026-12-28-core-calls-review.md）
class Float
  def width = size
end

class NilClass
  def nil? = size
end

begin
  1.5.width
rescue NameError => e
  puts "#{e.class}: #{e.message}"
end
begin
  nil.nil?
rescue NameError => e
  puts "#{e.class}: #{e.message}"
end
