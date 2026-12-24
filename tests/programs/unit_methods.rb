# define_method を並べて作ったメソッドの仕様の題材
class Units
  [[:feet, 12], [:yards, 36]].each { |name, inches| define_method("#{name}_to_inches") { |n| n * inches } }
end

u = Units.new
p u.feet_to_inches(5), u.yards_to_inches(-2)
