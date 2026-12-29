# 読めるが、意味論がクラスの定義を受け付けない（組み込みのクラスを開いて method_missing を定義している）プログラム
class String
  def method_missing(name, *args) = name == :shout ? "#{self}!" : super
end

puts "hi".shout
