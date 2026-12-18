# lean-out-of-model: spinel
# IN6MASK など int64 を超える整数リテラルを使う。Spinel は IN6MASK から計算した値を（int64 に収まる値になっても）Bignum の型で持ち、
# CRuby と同じ結果になる。意味論は値で決めるので、`(IN6MASK >> masklen) << masklen` で int64 に収まった値を左にずらすところを RangeError にし、Spinel モードでは対象外になる
# （docs/decisions/2026-12-18-bignum.md）。
# Spinel の packages/ipaddr/ipaddr.rb（2026.10.25、2814693f6。ruby/ipaddr 1.2.8 をそのまま取り込んだもの）の、IPv6 の
# アドレスとマスクの計算の核を spinelean の Ruby に書き写したもの（Ruby のライセンスか 2 条項 BSD ライセンス、
# Copyright Hajimu UMEMOTO and Akinori MUSHA）。長いコメントは省いた。IPv4 の枝は tests/programs/ip4_addr.rb。書き換えたところ:
# - クラスの名前を IPAddr から Ip6Addr にし、IPv6 だけを残した（@family・IPv4 の枝・zone_id・文字列の読み取りを外した。
#   文字列の読み取りは正規表現と Socket を使う）。IN6MASK を使う枝だけを残している
# - 例外のクラスは IPAddr::InvalidAddressError・InvalidPrefixError から、その祖先の ArgumentError にした
# - mask の self.clone.mask!(n) は、同じ @addr・@mask_addr を持つオブジェクトを作る Ip6Addr.new(@addr, @mask_addr).mask!(n) にした
#   （initialize は @addr・@mask_addr を受け取るだけにした）。mask! は整数の長さだけを受ける
# - IPAddr.new(n, Socket::AF_INET6) は、set(n) で範囲を確かめて @mask_addr を IN6MASK にするのと同じなので、トップレベルの ip6(n) にした
# - include? は coerce_other と family の比較を外した（受け手と引数はどちらも Ip6Addr）
# - to_string は zone_id を外し、_to_string の IPv6 の枝（gsub!）を、置き換えた文字列を返す gsub にした
#   （"%.32x" % addr は 32 文字なので、gsub! が nil を返すことはない）
# 仕様: lean/SpinelSem/Specs/Ip6Addr.lean（mask の結果、ホストのアドレスの include? が x & mask == net と同値なこと、
# mask(n) の prefix が n に戻ること、ipv4_mapped? が ::ffff:0:0/96 に含まれることと同値なこと）
class Ip6Addr
  IN6MASK = 0xffffffffffffffffffffffffffffffff

  def initialize(addr, mask_addr)
    @addr = addr
    @mask_addr = mask_addr
  end

  def set(addr)
    if addr < 0 || addr > IN6MASK
      raise ArgumentError, "invalid address: #{addr}"
    end
    @addr = addr
    self
  end

  def mask!(prefixlen)
    if prefixlen < 0 || prefixlen > 128
      raise ArgumentError, "invalid length"
    end
    masklen = 128 - prefixlen
    @mask_addr = ((IN6MASK >> masklen) << masklen)
    @addr = ((@addr >> masklen) << masklen)
    self
  end

  def mask(prefixlen)
    Ip6Addr.new(@addr, @mask_addr).mask!(prefixlen)
  end

  def to_i
    @addr
  end

  def begin_addr
    @addr & @mask_addr
  end

  def end_addr
    @addr | (IN6MASK ^ @mask_addr)
  end

  def include?(other)
    begin_addr <= other.begin_addr && end_addr >= other.end_addr
  end

  def prefix
    n = IN6MASK ^ @mask_addr
    i = 128
    while n.positive?
      n >>= 1
      i -= 1
    end
    i
  end

  def ipv4_mapped?
    (@addr >> 32) == 0xffff
  end

  def to_string
    ("%.32x" % @addr).gsub(/.{4}(?!$)/, '\&:')
  end
end

def ip6(addr)
  Ip6Addr.new(0, Ip6Addr::IN6MASK).set(addr)
end

net = ip6(0x20010db8_0000_0000_0000_0000_0000_0001).mask(32)
p net.to_string
p net.prefix
p net.include?(ip6(0x20010db8_ffff_0000_0000_0000_0000_0042))
p net.include?(ip6(0x20010db9_0000_0000_0000_0000_0000_0001))
p ip6(0xfe80_0000_0000_0000_1234_5678_9abc_def0).mask(10).to_string
p ip6(0x1).mask(0).include?(ip6(Ip6Addr::IN6MASK))
p ip6(0xffff_c0a8_0101).ipv4_mapped?
p ip6(0xfffe_c0a8_0101).ipv4_mapped?
p ip6(0xffff_c0a8_0101).to_string
p ip6(0xffff_c0a8_0101).mask(96).prefix
begin
  ip6(Ip6Addr::IN6MASK + 1)
rescue ArgumentError => e
  p e.message
end
begin
  ip6(0).mask(129)
rescue ArgumentError => e
  p e.message
end
