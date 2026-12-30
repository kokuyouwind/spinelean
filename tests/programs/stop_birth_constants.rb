# クラスの本体の先頭で入れる定数を、上のクラスの self::K から読む（docs/decisions/2026-12-30-block-and-file-stops.md）

class Writer
  KIND = "base"
  def self.label = "#{name}/#{self::KIND}"
end
class Wave < Writer
  def x = 1
  KIND = "w"
end
class Plain < Writer
end

[Writer, Wave, Plain].each { |k| puts k.label }
