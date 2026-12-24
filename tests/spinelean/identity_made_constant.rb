# 同一性を比べるプログラムの、initialize が代入前の自分の定数を読む形（NameError のメッセージが CRuby と違うので読まない）
class C
  def initialize
    @a = K
  end
end
p nil.equal?(nil)
begin
  K = C.new
rescue NameError => e
  puts e.message
end
