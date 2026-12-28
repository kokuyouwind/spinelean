# 自作の inspect が ASCII でない文字を返すオブジェクトも、どのパターンにも合わなければ NoMatchingPatternError
class Foo
  def inspect = "é"
end
begin
  case Foo.new
  in Integer then 1
  end
rescue NoMatchingPatternError
  puts "none"
end
