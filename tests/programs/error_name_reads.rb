# 例外の name は、文面からでなく、起こした呼び出しと引数で決まる
def name_of
  yield
rescue NameError => e
  [e.class, e.name]
end

p name_of { nil.zork }
p name_of { 5.send(:nope, 1) }
p name_of { raise NameError.new("text", :given) }
p name_of { raise NameError, "undefined method 'fake' for nil" }
p name_of { raise NoMethodError.new("text", :called) }

begin
  raise "plain"
rescue => e
  p((e.name rescue $!.message))
end
