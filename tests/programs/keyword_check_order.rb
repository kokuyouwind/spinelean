# 引数を調べる順と、そこで変わる変数。書き換え（harness/source_rewrite_keyword_box.rb・source_rewrite_forms.rb）が保つもの
class Basket
  def merge(x = nil, **kw)
    [:own, x, kw]
  end
end

# 引数の中で受け手の変数を変えても、受け手は変わらない
r = Basket.new
p r.merge(r = {a: 1}, k: 2)
p r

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
