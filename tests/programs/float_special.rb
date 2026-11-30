# 段階6（Float）: 0 で割った結果（Infinity・NaN）と、NaN の比較、巨大な値・非正規化数
inf = 1.0 / 0
nan = 0.0 / 0.0
puts inf
puts -inf
puts nan
puts nan == nan
puts nan != nan
puts nan < 1.0
puts nan >= 1.0
puts inf > 1e308
puts inf - inf
puts 1 / 0.0
puts -1 / 0.0
puts 1e308 * 10
puts 5e-324 / 2
puts 1e400
puts inf == inf
puts 3 < inf
