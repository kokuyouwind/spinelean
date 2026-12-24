# 引数を調べる順と、ブロックの中の break。書き換え（harness/source_rewrite_keyword_box.rb・source_rewrite_forms.rb）が保つもの
# 引数の誤りは、本体の rescue と ensure には届かない
def go(k:)
  raise ArgumentError, "inner" if k == 0
  :body
rescue ArgumentError
  :caught
ensure
  puts "ensure"
end
alias again go

begin
  p go
rescue ArgumentError => e
  puts "outside: #{e.message}"
end
p again(k: 1)
p go(k: 0)

class Box
  def initialize = yield
end
# for の break は、for だけを終える
p(Box.new { for i in [1]; break 3; end }.is_a?(Box))
p Box.new { break 5 }
