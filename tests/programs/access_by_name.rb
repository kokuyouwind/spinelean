# 名前を実行時に決めて、定数・インスタンス変数・メソッドの有無を調べる（docs/decisions/2026-12-24-array-pack.md）

class Circle
  def area(r) = 3 * r * r
end

class Square
  def area(r) = r * r
end

class Config
  SIZES = [1, 2]
  def self.read(name) = const_get(name)

  def initialize(host, port)
    @host = host
    @port = port
  end

  def update(pairs)
    pairs.each { |k, v| instance_variable_set("@#{k}", v) }
    self
  end
end

p Config.read(:SIZES)
c = Config.new("a", 80).update({ "port" => 81 })
p c.instance_variable_get(:@host), c.instance_variable_get("@" + "port")
p c.instance_variable_defined?(:@port), c.instance_variable_defined?("@none"), c.instance_variable_get("@none")
begin
  c.instance_variable_get("port")
rescue NameError => e
  puts e.message
end
p c.respond_to?(:update, true), c.respond_to?(:puts, true), c.respond_to?(:nothing, true)

%w[Circle Square].each { |name| p Object.const_get(name).new.area(4) }
begin
  Object.const_get("Tri" + "angle")
rescue NameError => e
  puts e.message
end

%i[+ * - |].each { |op| p [7, 2, 3].inject(op), [7, 2, 3].reduce(10, op) }
p [].inject(:+), (1..5).reduce(:*), ["a", "b"].inject("+"), [12, 18].reduce(:gcd)
