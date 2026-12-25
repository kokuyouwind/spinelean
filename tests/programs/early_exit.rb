# exit・abort と SystemExit。受け取られない exit は、ensure を動かしてから静かに終わる（docs/decisions/2026-12-25-exit.md）
def check(args)
  abort "no arguments" if args.empty?
  exit 2 if args.size > 2
  args.size
end

def status_of(args)
  "ok #{check(args)}"
rescue StandardError
  "not here"
rescue SystemExit => e
  "#{e.class} #{e.status} #{e.success?} #{e.message}"
end

puts status_of([]), status_of([1]), status_of([1, 2, 3])

class Finished < SystemExit; end

begin
  raise Finished.new(true, "all done")
rescue SystemExit => e
  puts "#{e.message}: #{e.status}"
end

[3, 1, 4].each do |x|
  begin
    puts x
    exit if x == 1
  ensure
    puts "checked #{x}"
  end
end
puts "never printed"
