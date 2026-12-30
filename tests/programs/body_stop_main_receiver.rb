# main の値と、例外の受け手のクラス（docs/decisions/2026-12-30-class-body-stops.md）

def noisy = (puts "ran"; nil)
x = self
begin
  noisy.nope
rescue NoMethodError => e
  p e.receiver.class, e.message, e.class
end
p x.class
p((x.gone rescue $!.class))
