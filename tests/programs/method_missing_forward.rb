# 呼び出しを、中に持つ値へ渡す method_missing（docs/decisions/2026-12-24-method-table.md）

class Recorder
  attr_reader :log

  def initialize(target)
    @target = target
    @log = []
  end

  def method_missing(name, *args, &block)
    @log << name
    @target.send(name, *args, &block)
  end

  def respond_to_missing?(name, include_private = false) = @target.respond_to?(name)
end

r = Recorder.new([3, 1, 2])
p r.sort, r.first, r.include?(9)
p r.map { |x| x * 2 }
p r.log, r.respond_to?(:sort), r.respond_to?(:color)

# クラスそのものが答える形
class Quiet
  def self.method_missing(name, *args) = "#{name}(#{args.join(", ")})"
  def self.respond_to_missing?(name, include_private = false) = true
end
puts Quiet.anything(1, 2), Quiet.other
