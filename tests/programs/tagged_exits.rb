# Symbol でない札の catch / throw と、端のない Range の cover?（docs/decisions/2026-12-30-exception-range-rest.md）
def leave(tag, value)
  catch(tag) { throw tag, value }
end

def allowed(limit, n)
  (..limit).cover?(n)
end

p leave(3, :done)
p leave("stop", [1, 2])
p leave(nil, 4)
p allowed(10, 10), allowed(10, 11), allowed(-1, -5)
