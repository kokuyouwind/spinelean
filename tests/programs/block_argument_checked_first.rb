# spinel-bug: reports/2026-12-28-block-argument-order.md
# `&x` の x が Proc にできなければ、メソッドを探す前に TypeError になる
class Shelf; end
def ask(b) = Shelf.new.nosuch(&b)
[3, nil, "s"].each do |b|
  ask(b)
rescue StandardError => e
  puts e.class
end
