# 送るメソッドの名前を、文字列をつないで作る（docs/decisions/2026-12-30-class-body-stops.md）

class Door
  def open(*a) = [:open, *a]

  private

  def hidden = :hidden
end

d = Door.new
p d.public_send("op" + "en")
p d.send("hid" + "den")
p d.public_send(("op" + "en").to_sym, 1)
begin
  d.public_send("hid" + "den")
rescue NoMethodError => e
  puts e.message
end
