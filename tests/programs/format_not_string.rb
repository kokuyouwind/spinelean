# format・sprintf の1つ目が String でないときは TypeError（docs/decisions/2026-12-25-rewrite-mistakes.md）。
# `f % x` と違い、f のクラスの `%` は呼ばない。引数は先に計算する
def show(f, x)
  p format(f, x)
rescue TypeError => e
  puts "#{e.class}: #{e.message}"
end

def note(x)
  puts "note #{x}"
  x
end

[nil, true, false, 3, 1.5, :a, [1], { a: 1 }].each { |f| show(f, [3]) }
show("%p", [3])
begin
  sprintf(note(7), note(2), :b)
rescue TypeError => e
  puts e.message
end
begin
  p 7 % [3]
rescue TypeError => e
  puts e.message
end
p 7 % 4, "%s" % :b
