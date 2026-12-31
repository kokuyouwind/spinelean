# spinel-bug: reports/2027-01-01-keyword-init-splat-hash.md
# keyword_init のある Struct に、*xs で Hash を1つ渡す（docs/decisions/2027-01-01-argument-rest-stops.md）
K = Struct.new(:a, :b, keyword_init: true)
xs = [{a: 3}]
p K.new(*xs)
