# 終わるときに動くブロック（at_exit と END）。後に頼んだものから動く（docs/decisions/2026-12-25-exit-hooks.md）
log = []

def finish(log, name) = at_exit { log << name; puts log.join(" ") }

finish(log, "first")
finish(log, "second")

2.times { |i| at_exit { log << "loop#{i}" } }

at_exit do
  log << "outer"
  at_exit { log << "inner" }
end

END { puts "end: #{log.size}" }

log << "main"
puts "body done"
