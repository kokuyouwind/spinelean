# 入れ子のクラスの別名、`class Short < self`、フックに渡るクラスの名前、2つに分けたモジュール、本体の途中の rescue、ない定数の文面
# （docs/decisions/2026-12-28-namespace-stops.md）。書き出す形式の一覧。
class Format
  NAMES = []

  def self.inherited(kind)
    super
    NAMES << kind.name
  end

  def self.label = "[#{self}]"
end

module Export
  Failure = ArgumentError

  class Csv < Format
    def join(xs) = xs.map(&:to_s).join(",")

    class Short < self
      def join(xs) = super(xs.first(2))
    end
  end
end

module Export
  begin
    raise Failure, "no rows"
  rescue Failure => e
    puts e.message
  end

  def self.default = Csv::Short
end

puts Format::NAMES
puts Export.default.label
puts Export.default.new.join([1, 2, 3])
p Export::Csv::Short.superclass, defined?(Export::Xml)

begin
  Export::Xml
rescue NameError => e
  puts e.message
end
