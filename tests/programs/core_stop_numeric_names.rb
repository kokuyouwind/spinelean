# Numeric を継承したクラスの、上のクラスの表示と ancestors
module Units
  class Meter < Numeric
    def to_f = 2.0
  end
end
p Units::Meter.superclass, Units::Meter.ancestors.include?(Numeric), Units::Meter.new.is_a?(Numeric)
