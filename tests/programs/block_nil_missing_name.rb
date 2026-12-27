# & で nil を渡して、ないメソッドを呼ぶ
k = nil
begin
  self.zork(&k)
rescue StandardError => e
  p e.message
end
