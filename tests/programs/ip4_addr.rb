# Spinel の packages/ipaddr/ipaddr.rb（2026.10.25、2814693f6。ruby/ipaddr 1.2.8 をそのまま取り込んだもの）の、IPv4 の
# アドレスとマスクの計算の核を spinelean の Ruby に書き写したもの（Ruby のライセンスか 2 条項 BSD ライセンス、
# Copyright Hajimu UMEMOTO and Akinori MUSHA）。長いコメントは省いた。書き換えたところ:
# - クラスの名前を IPAddr から Ip4Addr にし、IPv4 だけを残した（@family・IPv6 の枝・zone_id・文字列の読み取りを外した。
#   文字列の読み取りは正規表現を使う）。IN4MASK を使う枝だけを残している
# - 例外のクラスは IPAddr::InvalidAddressError・InvalidPrefixError から、その祖先の ArgumentError にした
# - mask の self.clone.mask!(n) は、同じ @addr・@mask_addr を持つオブジェクトを作る Ip4Addr.new(@addr, @mask_addr).mask!(n) にした
#   （initialize は @addr・@mask_addr を受け取るだけにした）。mask! は整数の長さだけを受ける
# - IPAddr.new(n, Socket::AF_INET) は、set(n) で範囲を確かめて @mask_addr を IN4MASK にするのと同じなので、トップレベルの ip4(n) にした
# - include? は coerce_other と family の比較を外した（受け手と引数はどちらも Ip4Addr）
# - to_s は IPv4 では to_string（_to_string(@addr)）と同じなので、to_string の名前で _to_string の IPv4 の枝を書いた
#   （spinelean の Ruby は to_s を定義し直せない）
# 仕様: lean/SpinelSem/Specs/Ip4Addr.lean（mask の結果、ホストのアドレスの include? が x & mask == net と同値なこと、
# mask(n) の prefix が n に戻ること）
class Ip4Addr
  IN4MASK = 0xffffffff

  def initialize(addr, mask_addr)
    @addr = addr
    @mask_addr = mask_addr
  end

  def set(addr)
    if addr < 0 || addr > IN4MASK
      raise ArgumentError, "invalid address: #{addr}"
    end
    @addr = addr
    self
  end

  def mask!(prefixlen)
    if prefixlen < 0 || prefixlen > 32
      raise ArgumentError, "invalid length"
    end
    masklen = 32 - prefixlen
    @mask_addr = ((IN4MASK >> masklen) << masklen)
    @addr = ((@addr >> masklen) << masklen)
    self
  end

  def mask(prefixlen)
    Ip4Addr.new(@addr, @mask_addr).mask!(prefixlen)
  end

  def to_i
    @addr
  end

  def begin_addr
    @addr & @mask_addr
  end

  def end_addr
    @addr | (IN4MASK ^ @mask_addr)
  end

  def include?(other)
    begin_addr <= other.begin_addr && end_addr >= other.end_addr
  end

  def prefix
    n = IN4MASK ^ @mask_addr
    i = 32
    while n.positive?
      n >>= 1
      i -= 1
    end
    i
  end

  def to_string
    (0..3).map { |i| (@addr >> (24 - 8 * i)) & 0xff }.join('.')
  end
end

def ip4(addr)
  Ip4Addr.new(0, Ip4Addr::IN4MASK).set(addr)
end

net = ip4(0xc0a80123).mask(24)
p net.to_string
p net.prefix
p net.include?(ip4(0xc0a80164))
p net.include?(ip4(0xc0a80264))
p ip4(0x0a010203).mask(8).to_string
p ip4(0x0a010203).mask(0).include?(ip4(0xffffffff))
p ip4(0x0a010203).to_string
begin
  ip4(0x100000000)
rescue ArgumentError => e
  p e.message
end
