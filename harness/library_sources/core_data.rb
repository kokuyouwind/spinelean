# `Data` の代わりに、Data のクラスの親に使うクラス（docs/decisions/2026-12-28-definition-names.md）。メンバーを読む `__sr_get` と
# `initialize`・`with` は、DataBasePass（harness/source_rewrite_data_bases.rb）がクラスごとに作る。
# 使うメソッドだけをファイルの先頭に入れる。1行に1つの文だけを書く。
class Data__sr_base
  def __sr_names = []
  def __sr_labels = []
  def __sr_slot(k) = nil
  def __sr_all = []
  def __sr_get(i) = i
  def members = __sr_names
  def deconstruct = __sr_all
  def to_h
    h = {}
    i = 0
    while i < __sr_names.size
      if block_given?
        r = yield(__sr_names[i], __sr_get(i))
        raise TypeError, "wrong element type #{r.class} (expected array)" unless r.is_a?(Array)
        raise ArgumentError, "element has wrong array length (expected 2, was #{r.size})" if r.size != 2
        h[r[0]] = r[1]
      else
        h[__sr_names[i]] = __sr_get(i)
      end
      i += 1
    end
    h
  end
  def deconstruct_keys(ks)
    h = {}
    return __sr_names.zip(__sr_all).to_h if ks.nil?
    raise TypeError, "wrong argument type #{ks.class} (expected Array or nil)" unless ks.is_a?(Array)
    return h if ks.size > __sr_names.size
    ks.each do |k|
      __sr_out_of_model("deconstruct_keys with a key that is not a Symbol") unless k.is_a?(Symbol)
      return h if __sr_slot(k).nil?
      h[k] = __sr_get(__sr_slot(k))
    end
    h
  end
  def ==(o)
    return true if self.equal?(o)
    o.class == self.class && __sr_all == o.__sr_all
  end
  def eql?(o)
    return true if self.equal?(o)
    o.class == self.class && __sr_all.eql?(o.__sr_all)
  end
  def hash = [self.class.to_s, __sr_all].hash
  def inspect = __sr_inspect
  def to_s = __sr_inspect
  def __sr_title = "#<data #{self.class.to_s}"
  def __sr_inspect
    if $__sr_data_showing.any? { |x| x.equal?(self) }
      return __sr_title + ":...>" if __sr_title.start_with?("#<data ")
      __sr_out_of_model("a Data without a name in itself")
    end
    $__sr_data_showing << self
    begin
      __sr_fields
    ensure
      $__sr_data_showing.pop
    end
  end
  def __sr_fields
    s = __sr_title
    i = 0
    while i < __sr_names.size
      s += i > 0 ? ", " : " "
      t = __sr_get(i).inspect
      __sr_out_of_model("inspect that does not return a String") unless t.is_a?(String)
      s += __sr_labels[i] + "=" + t
      i += 1
    end
    s + ">"
  end
end
