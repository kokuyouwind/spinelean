# `class N < Numeric` の親の代わりに使うクラス（docs/decisions/2026-12-24-core-bases.md）。CRuby の numeric.c と同じ順に、
# 子クラスの演算子を呼ぶ。使うメソッドだけを CoreBasePass（harness/source_rewrite_core_bases.rb）がファイルの先頭に入れる。1行に1つの文だけを書く。
class Numeric__sr_base
  include Comparable
  def <=>(other) = self.equal?(other) ? 0 : nil
  def eql?(v) = v.is_a?(Numeric__sr_base) ? self.equal?(v) || (self == v ? true : false) : v.nil? || v.is_a?(Integer) || v.is_a?(Float) || v.is_a?(String) ? false : __sr_out_of_model("eql? of a subclass of Numeric")
  def +@ = self
  def -@ = __sr_out_of_model("-@ of a subclass of Numeric that does not define it")
  def integer? = false
  def real? = true
  def real = self
  def finite? = true
  def infinite? = nil
  def zero? = self == 0
  def nonzero? = self.zero? ? nil : self
  def positive? = self > 0
  def negative? = self < 0
  def abs = self < 0 ? -self : self
  def magnitude = self < 0 ? -self : self
  def abs2 = self * self
  def floor(*n) = self.to_f.floor(*n)
  def ceil(*n) = self.to_f.ceil(*n)
  def round(*n) = self.to_f.round(*n)
  def truncate(*n) = self.to_f.truncate(*n)
  def div(other) = __sr_quotient(other)
  def __sr_quotient(other)
    raise(ZeroDivisionError, "divided by 0") if other == 0
    (self / other).floor
  end
  def %(other) = self - other * self.div(other)
  def modulo(other) = self - other * self.div(other)
  def divmod(other) = [__sr_quotient(other), self - other * self.div(other)]
  def fdiv(other) = self.to_f / (other.is_a?(Numeric__sr_base) ? __sr_out_of_model("coerce of a subclass of Numeric") : other)
end
