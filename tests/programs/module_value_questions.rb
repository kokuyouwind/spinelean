# モジュールの値への問い合わせと、クラスでたずねる any? など（docs/decisions/2026-12-30-hook-and-body-stops.md）。
# 形は Spinel の test/（コミット 3e1072e301、MIT） の class_value_reflection_on_poly_ivar.rb・boxed_quantifier_pattern.rb から
module Program
  PROGRAM_NAME = "prog"
  def greet = "hi"
end
[Program, 123].each do |k|
  p k.respond_to?(:const_defined?) && k.const_defined?(:PROGRAM_NAME)
end
xs = [[3, 1, "a"], 5][0]
p xs.any?(Integer), xs.all?(Comparable), xs.none?(1..2)

