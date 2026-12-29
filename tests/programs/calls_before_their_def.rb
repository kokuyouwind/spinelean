# まだ動いていない `def` の名前を、ブロックの中で変数のように書いて呼ぶ形と、ブロックを付けて呼ぶ形。例外の文が決まる
def attempt
  p yield
rescue NoMethodError, NameError => e
  puts "#{e.class}: #{e.message}"
end
def base = 1
attempt { later }
attempt { twice { |v| [v, base] } }
def later = 2
def twice = [yield(base), yield(later)]
attempt { later }
attempt { twice { |v| [v, base] } }
