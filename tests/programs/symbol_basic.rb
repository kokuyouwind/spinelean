# 段階38: Symbol のリテラル・to_s・to_sym・inspect・==・puts と式展開と p・配列の中の Symbol・case/when のパターン
s = :apple
puts s
p s
puts s.inspect
puts "fruit: #{s}"
puts s == :apple
puts s == :banana
puts s != :apple
puts s == "apple"
puts s.to_s == "apple"
puts "apple".to_sym == s
p s.to_sym
puts s.length
puts s.size
p [:a, :b?, :c!, :d=, :E, :_f, 1, "g"]
puts [:x, :y]
puts "#{[:x, "y"]}"

def kind(x)
  case x
  when :red, :green then "color"
  when :circle then "shape"
  when 1 then "one"
  else "other"
  end
end

puts kind(:red)
puts kind(:green)
puts kind(:circle)
puts kind(1)
puts kind("red")

def flip(x)
  if x == :on
    :off
  else
    :on
  end
end

p flip(:on)
p flip(flip(:on))
p :abc.to_s.length
