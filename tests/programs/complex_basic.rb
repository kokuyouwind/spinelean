# Complex の作り方・算術・表示（docs/decisions/2026-12-15-rational-complex.md）
z = Complex(1, 2)
w = Complex(3, -4)
p z
p w
puts z
puts w
p z + w
p z - w
p z * w
p z * z
p z + 1
p z - 1
p z * 2
p 1 + z
p 2 * z
p 1 - z
p -z
p z.real
p z.imaginary
p z.imag
p z.rectangular
p z.rect
p z.conjugate
p z.conj
p z.abs2
p z == Complex(1, 2)
p z == 1
p Complex(1, 0) == 1
p 1 == Complex(1, 0)
p z != w
p z ** 0
p z ** 3
p Complex(1)
p 2.i
p 3.to_c
p 2i
p 3 + 4i
p z.real?
p z.zero?
p Complex(0, 0).zero?
p z.finite?
p z.to_s
p z.inspect
p "z = #{z}"
p Complex(3, 0).to_i
p Complex(3, 0).to_r
p Complex(1, 0) <=> Complex(2, 0)
p z <=> 1
p z.eql?(Complex(1, 2))
p z.is_a?(Complex)
p z.is_a?(Numeric)
begin
  z.to_i
rescue RangeError => e
  p e.message
end
