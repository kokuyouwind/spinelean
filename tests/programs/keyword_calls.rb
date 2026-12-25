# 組み込みのメソッドに渡すキーワード引数の残り（docs/decisions/2026-12-25-keyword-calls.md）。
# 値が式のもの、`**h`、知らないキーワードを、動かすときに調べる。
def note(v)
  puts "note #{v}"
  v
end

def attempt
  yield
rescue ArgumentError, TypeError, KeyError => e
  puts "#{e.class}: #{e.message}"
end

trim = [1].empty?
none = {}
table = Hash.new(0, capacity: note(3))
table[:a] += 1
p table, table[:b]

p "a\nb\n".lines(chomp: !trim), "a\nb\n".lines(chomp: trim)
"x,y".each_line(",", chomp: !trim) { |l| p l }
p "k=v".match(/(?<name>\w)=(?<value>\w)/).named_captures(symbolize_names: !trim)
p 2.5.round(half: note(:even)), 2.5.round(half: trim ? :even : :down)
p "caf\u00e9".encode("US-ASCII", undef: :replace), "caf\u00e9".encode("US-ASCII", undef: :replace, replace: "e")
p Rational("1/3", exception: trim), Rational("x", exception: trim)
p "abc".unpack1("a*", offset: note(1))
p [1, 2].push(**none), [1, 2].push(k: 3), [3].send(:push, k: 4)
p proc { |a, b| [a, b] }.parameters(lambda: true)
s = String.new("ab", capacity: 10)
s << "c"
p s

frozen = [1].clone(freeze: !trim)
p frozen.frozen?

attempt { "a".lines(chop: true) }
attempt { Hash.new(size: 3) }
attempt { 2.5.round(half: :middle, digits: 1) }
attempt { format("%<a>d %<b>d", a: 1) }
attempt { format("%d %<b>d", 2, b: 1) }
attempt { Rational([1], exception: !trim) }
attempt { "a".encode("US-ASCII", undef: :skip) }
