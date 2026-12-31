# initialize の中の freeze と、Hash のキー・case に使うクラスの freeze（docs/decisions/2027-01-01-argument-rest-stops.md）
class P
  attr_reader :log
  def initialize = (@log = []; freeze)
  def freeze
    @log << :f
    super
  end
end
p P.new.log, P.new.frozen?
begin; P.new.instance_variable_set(:@log, 2); rescue => e; p e.class; end
class V
  def freeze = (self.a.freeze; super)
  attr_accessor :a
  def ==(o) = o.is_a?(V)
end
h = {V.new => 1}
p h.size, V.new.frozen?, (x = V.new; x.a = "a"; x.freeze.a.frozen?)
case V.new
when V then p 1
end
