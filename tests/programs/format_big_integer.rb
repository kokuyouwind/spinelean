# 2**53 を超える整数の %f は、Float にせずに整数の桁をそのまま書く
x = 94906267 * 94906267
puts format("%f", x), format("%.0f", -x), format("%+030.3f|", x), format("%-30.1f|", x)
puts format("%f", 9223372036854775807), format("%.3f", 2**70 + 1), "%.1f" % x
