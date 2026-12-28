# 自作の to_s があるファイルでも（to_s が出力しても）、自分を含む配列の puts は 2回目を [...] と書く
class Integer
  def to_s
    puts "called"
    "n"
  end
end
a = [2]
a << a
puts a
puts 1, a
puts [[a], 3]
