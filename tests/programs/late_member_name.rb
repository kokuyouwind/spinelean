# モジュールの中の名前だけの呼び出しは、クラスを開き直してその名前を定義するより前なら NameError
module Titled
  def loud = title.to_s
end
class Blank; include Titled; end
begin
  Blank.new.loud
rescue NameError => e
  puts "#{e.class}: #{e.message}"
end
class Blank
  def title(x) = x
end
p Blank.new.title(1)
