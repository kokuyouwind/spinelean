# Spinel の builtins/integer.rb（2026.10.25、2814693f6）の Integer#digits・bit_length・ceildiv を、組み込みクラスを開く形のまま
# spinelean の Ruby に書き写したもの。長いコメントは省いた。書き換えたところ:
# - digits: Float の基数を to_int で切り捨てる行と、TypeError のメッセージに基数のクラス名を入れるところを外した
#   （Integer でない基数は、メッセージを固定した TypeError にした）
# - ceildiv: Integer の引数の枝だけを残した（Float・Rational の枝は外し、ほかは TypeError のまま）
# - bit_length・ceildiv は意味論が組み込みとして扱う名前で、定義し直せないので bit_length_r・ceildiv_r にした
# 仕様: lean/SpinelSem/Specs/IntDigitsOpen.lean（組み込みの digits・bit_length・ceildiv と同じ結果になること、
# digits は各桁が基数未満で桁から元の数に戻ること、bit_length は 2^(r-1) <= n < 2^r、ceildiv は b(q-1) < a <= bq）
class Integer
  def digits(base = 10)
    unless base.is_a?(Integer)
      raise TypeError, "no implicit conversion into Integer"
    end
    raise ArgumentError, "negative radix" if base < 0
    raise ArgumentError, "invalid radix #{base}" if base < 2
    raise Math::DomainError, "out of domain" if self < 0
    return [0] if self == 0
    result = []
    n = self
    while n > 0
      result << n % base
      n /= base
    end
    result
  end

  def bit_length_r
    n = self < 0 ? ~self : self
    b = 0
    while n >= 65536
      b += 16
      n = n >> 16
    end
    if n >= 256 then b += 8; n = n >> 8 end
    if n >= 16 then b += 4; n = n >> 4 end
    if n >= 4 then b += 2; n = n >> 2 end
    if n >= 2 then b += 1; n = n >> 1 end
    b + n
  end

  def ceildiv_r(other)
    if other.is_a?(Integer)
      -(self.div(-other))
    else
      raise TypeError, "not an integer"
    end
  end
end

p 1203.digits
p 0.digits
p 255.digits(16)
p 9223372036854775807.digits(1000)
begin
  (-5).digits
rescue Math::DomainError => e
  puts e.message
end
begin
  5.digits(1)
rescue ArgumentError => e
  puts e.message
end
p 0.bit_length_r
p 1.bit_length_r
p 255.bit_length_r
p 256.bit_length_r
p(-1.bit_length_r)
p(-256.bit_length_r)
p 9223372036854775807.bit_length_r
p 7.ceildiv_r(2)
p(-7.ceildiv_r(2))
p 7.ceildiv_r(-2)
p 6.ceildiv_r(3)
begin
  7.ceildiv_r(0)
rescue ZeroDivisionError => e
  puts e.message
end
