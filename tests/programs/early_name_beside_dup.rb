# 後に書いた def の NameError を、Proc の写しがあるファイルでも同じにする（docs/decisions/2026-12-30-core-reopen-more.md）

def total = base + 1

def attempt
  p yield
rescue NameError => e
  puts "#{e.class}: #{e.message.split(" for ")[0]}"
end

attempt { total }
def base = 5
attempt { total }

double = proc { |a| a * 2 }
p double.dup.call(4)
