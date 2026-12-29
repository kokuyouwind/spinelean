# 数・String・Object.new のインスタンス変数。凍結したものへの代入は、例外のクラスだけを見る
xs = [5, nil, +"s", [1], Object.new, 1.5]
xs[2].instance_variable_set(:@a, 1)
xs[4].instance_variable_set(:@a, 2)
xs[4].freeze
p xs.map { |x| x.instance_variables }
p xs.map { |x| x.instance_variable_get(:@a) }
p xs.map { |x| x.instance_variable_defined?(:@a) }
xs.each do |x|
  x.instance_variable_set(:@b, 3)
rescue FrozenError => e
  p e.class
end
p xs[3].instance_variables
