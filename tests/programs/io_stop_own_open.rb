# open という名前のメソッドを持つクラスと、File
class Door
  def self.open(x) = "class #{x}"
  def open(x) = "door #{x}"
end
File.write("io_stop_open.tmp", "ab")
p Door.open(1), Door.new.open(2), File.open("io_stop_open.tmp") { |f| f.read }
File.delete("io_stop_open.tmp")
