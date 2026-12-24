# 名前に `#{` を含む Symbol を instance_variable_get に渡す形（docs/decisions/2026-12-24-array-pack.md）

class C
  def initialize = @x = 7
end
begin
  p C.new.instance_variable_get(:'@#{:x}')
rescue NameError => e
  p e.class
end
