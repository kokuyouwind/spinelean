# 入れ子の `Box::NilClass` の call は、大きさのわからない Enumerator の size に関係しない（docs/decisions/2026-12-28-string-symbol-rest.md）
module Box
  class NilClass
    def call = 99
  end
end
p "abc".each_line.size, Box::NilClass.new.call
