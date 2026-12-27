# 本体のある例外クラスの作り方（docs/decisions/2026-12-27-core-inheritance.md）
class Rejected < StandardError
  attr_reader :code

  def initialize(message = "rejected", code = 400)
    super(message)
    @code = code
  end

  def self.exception(message = "none") = new("[#{message}]", 422)
end

class Shouted < StandardError
  def self.new(message) = super("#{message}!")
end

class Quiet < StandardError
  def to_s = "quiet: #{super}"
end

def catching
  yield
rescue Rejected => e
  puts "#{e.class} #{e.message} #{e.code}"
rescue => e
  puts "#{e.class} #{e.message}"
end

catching { raise Rejected }
catching { raise Rejected, "a" }
catching { raise Rejected.new("b") }
catching { raise Shouted.new("c") }
[Rejected, Shouted, Quiet].each { |k| catching { raise k, "d" } }
[Shouted, Quiet].each { |k| puts k.new("e").message }

e = Rejected.new("f", 7)
copy = e.exception("g")
p copy.message, copy.code, copy.equal?(e), e.message
p e.dup.message, e.dup.code, e.frozen?, e.freeze.frozen?
