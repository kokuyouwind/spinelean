# 送り方ごとに違うキーワード引数を受け取る料金の内訳（docs/decisions/2026-12-24-keyword-box.md）
class ByWeight
  def parts(grams, base:, rate: 3) = [base, grams, rate]
end

class Flat
  def parts(grams, base:) = [base]
end

# どちらの送り方の parts を呼ぶかは、動かすまで決まらない
def quote(way, grams, base) = way.parts(grams, base: base)

def express(way, grams, base, rate) = way.parts(grams, rate: rate, base: base)

def try
  p yield
rescue ArgumentError => e
  puts e.message
end

[ByWeight.new, Flat.new].each do |way|
  try { quote(way, 20, 500) }
  try { express(way, 20, 500, 9) }
end
