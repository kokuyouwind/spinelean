# LocalJumpError の reason と exit_value（docs/decisions/2026-12-28-late-calls.md）
def ask
  yield
rescue LocalJumpError => e
  p [e.message, e.reason, e.exit_value]
end

def early = proc { |x| return x, 1 }

early_one = early
ask { early_one.call(7) }
ask { proc { break }.call }
begin
  proc { break "out" }.call
rescue LocalJumpError => e
  begin
    proc { break 9 }.call
  rescue LocalJumpError => f
    p f.exit_value
  end
  p e.reason, e.exit_value
end
h = Hash.new { |_, k| k == :z ? (break :gone) : k }
p h[:y]
ask { h[:z] }
