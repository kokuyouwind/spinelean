# 凍結した値に、そのクラスにないメソッドをブロックつきで呼ぶと、FrozenError ではなく NoMethodError
# （docs/decisions/2026-12-24-rational-operands.md）
def try(name)
  yield
  puts "#{name}: ok"
rescue => e
  puts "#{name}: #{e.class}"
end

xs = [[2, 1].freeze, { a: 1 }.freeze]
xs.each do |x|
  try("update") { x.update { |y| y } }
  try("merge!") { x.merge!({ b: 2 }) { |_, a, _| a } }
  try("map!") { x.map! { |y| y } }
  try("sort_by!") { x.sort_by! { |y| y } }
  try("uniq!") { x.uniq! { |y| y } }
  try("select!") { x.select! { |y| y } }
  try("delete_if") { x.delete_if { |y| y } }
end
h = { a: 1 }.freeze
try("transform_values!") { h.transform_values! { |y| y } }
try("transform_keys!") { h.transform_keys! { |y| y } }
