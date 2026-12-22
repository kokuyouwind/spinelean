# Math の双曲線関数・cbrt・log10・log1p・expm1・erf・erfc・gamma・lgamma（docs/decisions/2026-12-22-math-libm-rest.md）
def try
  yield
rescue Math::DomainError, TypeError => e
  puts e.message
end

p Math.sinh(1), Math.sinh(-0.5), Math.sinh(30.0), Math.sinh(-0.0), Math.sinh(-Float::INFINITY)
p Math.cosh(2.0), Math.cosh(0.25), Math.cosh(-1), Math.cosh(0), Math.cosh(1000), Math.cosh(-Float::INFINITY)
p Math.tanh(2.0), Math.tanh(-0.5), Math.tanh(40), Math.tanh(-0.0), Math.tanh(Float::INFINITY)
p Math.asinh(2.0), Math.asinh(-0.25), Math.asinh(1.0e10), Math.asinh(-0.0)
p Math.acosh(3), Math.acosh(1.5), Math.acosh(1), Math.acosh(Float::INFINITY)
p Math.atanh(0.25), Math.atanh(-0.1), Math.atanh(1), Math.atanh(-1.0), Math.atanh(-0.0)
p Math.cbrt(27), Math.cbrt(-8.0), Math.cbrt(2.0), Math.cbrt(10), Math.cbrt(-0.0), Math.cbrt(-Float::INFINITY)
p Math.log10(1000), Math.log10(2.0), Math.log10(0.001), Math.log10(1), Math.log10(0), Math.log10(Float::INFINITY)
p Math.log1p(1), Math.log1p(1.0e-10), Math.log1p(-0.5), Math.log1p(-1), Math.log1p(-0.0)
p Math.expm1(2.0), Math.expm1(1.0e-10), Math.expm1(-50), Math.expm1(710), Math.expm1(-0.0)
p Math.erf(2.0), Math.erf(-0.5), Math.erf(1), Math.erf(7), Math.erf(-0.0), Math.erf(-Float::INFINITY)
p Math.erfc(1), Math.erfc(-0.5), Math.erfc(4), Math.erfc(30), Math.erfc(-7), Math.erfc(0)
p Math.gamma(1), Math.gamma(5), Math.gamma(12.0), Math.gamma(200), Math.gamma(0.0), Math.gamma(-0.0)
p Math.lgamma(3), Math.lgamma(0.5), Math.lgamma(1), Math.lgamma(20.5), Math.lgamma(0.0), Math.lgamma(-0.0)
nan = Float::NAN
p Math.sinh(nan), Math.acosh(nan), Math.cbrt(nan), Math.gamma(nan), Math.lgamma(nan)
x = Float::INFINITY
p Math.lgamma(x)
minus = -x

try { Math.log10(-1) }
try { Math.log1p(-1.5) }
try { Math.acosh(0.5) }
try { Math.atanh(2) }
try { Math.gamma(-3) }
try { Math.gamma(minus) }
try { Math.lgamma(minus) }
try { Math.erf(nil) }
try { Math.cbrt("8") }

# 桁数: Math.log10 を使うふつうの書き方
def digit_count(n)
  Math.log10(n).floor + 1
end
p [1, 9, 10, 99, 100, 12345].map { |n| digit_count(n) }
