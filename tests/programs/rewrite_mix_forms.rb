# Several rewrites meet in one file: method_missing after a bare `private`, and a rescue
# variable that shares its name with other variables beside Object.new.

class Remote
  def initialize(zone) = @zone = zone
  def go = zip_it(1)

  private

  def zone = @zone

  def method_missing(name, *args)
    name.to_s.start_with?("z") ? [name, args, zone] : super
  end

  def respond_to_missing?(name, all = false) = name.to_s.start_with?("z") || super

  public

  def last = 9
end

remote = Remote.new(3)
p remote.zap(1), remote.go, remote.last
p remote.respond_to?(:zap), remote.respond_to?(:foo)
begin
  remote.foo
rescue NoMethodError => e
  puts e.message
end

class Echo
  private def method_missing(name, *args)
    [name, args]
  end

  def last = 9
end
p Echo.new.zap(1), Echo.new.last

marker = Object.new
puts "marker" if marker.equal?(marker)

def show(e)
  puts e
  raise ArgumentError, "bad"
rescue => e
  puts e
end
show([4])

[1, 2].each { |e| puts "#{e}!" }
e = [[5, 6], [5, 6]]
puts e
