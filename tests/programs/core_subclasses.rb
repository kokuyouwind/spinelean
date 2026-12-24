# 組み込みのメソッドや演算子を定義し直す、Hash と String の子クラス（docs/decisions/2026-12-24-core-bases.md）
class Settings < Hash
  def [](key) = super(key.to_s)

  def []=(key, value)
    super(key.to_s, value)
  end
end

settings = Settings.new
settings[:depth] = 2
settings[:depth] += 1
settings[:name] ||= "main"
p settings[:depth], settings["name"], settings.size

class Tag < String
  def ==(other) = other.is_a?(Tag) && other.size == size
end

p Tag.new("ab") == Tag.new("xy"), Tag.new("ab") != "ab"
p Tag.new("ab").class, { tag: Tag.new("cd") }[:tag].size
