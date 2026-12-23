# `require "ostruct"` の OpenStruct を、spinelean の Ruby で書いたもの（docs/decisions/2026-12-23-library-rewrite.md）。
# 項目を読み書きするメソッド（`o.name`・`o.name = v`）は、読むプログラムに出てくる名前の分だけ LibraryPass が足す。
# `__SR_OWN__` は、項目の名前になると OpenStruct のもともとのメソッドを隠す名前の一覧に置き換わる。1行に1つの文だけを書く。
class OpenStruct
  def initialize(hash = nil)
    @table = {}
    hash.each_pair { |k, v| @table[k.to_sym] = v } if hash
    __sr_out_of_model("an OpenStruct member that hides a method of OpenStruct") if @table.keys.any? { |k| __SR_OWN__.include?(k) }
  end
  def __sr_store(name, value)
    key = name.to_sym
    __sr_out_of_model("an OpenStruct member that hides a method of OpenStruct") if __SR_OWN__.include?(key)
    @table[key] = value
  end
  def [](name) = @table[name.to_sym]
  def []=(name, value)
    __sr_store(name, value)
  end
  def to_h
    __sr_out_of_model("OpenStruct#to_h with a block") if block_given?
    {}.merge(@table)
  end
  def each_pair
    __sr_out_of_model("OpenStruct#each_pair without a block") unless block_given?
    @table.each_pair { |pair| yield pair }
    self
  end
  def dig(name, *names)
    value = @table[name.to_sym]
    names.each do |k|
      __sr_out_of_model("OpenStruct#dig into a value other than Array, Hash and OpenStruct") unless value.nil? || value.is_a?(Array) || value.is_a?(Hash) || value.is_a?(OpenStruct)
      value = value[k] unless value.nil?
    end
    value
  end
  def delete_field(name)
    key = name.to_sym
    return @table.delete(key) if @table.key?(key)
    return yield if block_given?
    raise(NameError, "no field '#{key}' in #{inspect}")
  end
  def __sr_table = @table
  def ==(other)
    return false unless other.is_a?(OpenStruct)
    theirs = other.__sr_table
    @table.size == theirs.size && @table.all? { |k, v| theirs.key?(k) && v == theirs[k] }
  end
  def inspect = "#<OpenStruct" + @table.map { |k, v| " #{k}=#{v.inspect}" }.join(",") + ">"
  def to_s = inspect
end
