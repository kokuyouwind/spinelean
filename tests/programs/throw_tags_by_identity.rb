# 札は同一性で選ぶ。内側から順に探し、同じ文面でも違うオブジェクトの札には届かない
class Marker
  def to_s = "marker"
end

outer = Marker.new
inner = Marker.new
x = catch(outer) do
  y = catch(inner) { throw outer, 1 }
  [:inner_done, y]
end
p x

begin
  throw :gone, [1]
rescue UncaughtThrowError => e
  p e.tag, e.value, e.message
end

p(catch(nil) { throw nil, :none })
p(catch(1) { catch(2) { throw 1, :one }; :never })
p(catch { |t| catch(:other) { throw t, :own_tag }; :never })
