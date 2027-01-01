# 変数・配列・例外・Range の中の同じ String（docs/decisions/2027-01-01-string-sharing.md）
def told(s)
  raise ArgumentError, s
rescue ArgumentError => e
  e.message
end

def last_char(s) = s[-1]

a = +"ab-cd"
b = a
parts = a.partition("-")
parts[0] << "!"
b << "?"
p a, parts, a.equal?(b), parts[0].frozen?
p a.partition("z").map(&:frozen?), a.rpartition("z").map(&:frozen?)

sep = +", "
row = [a, +"x", +"ab"]
p row.join(sep), sep.equal?(sep.itself)
p format("%s|%-4s|", a, row[1]), "<%s>" % a, a % :y
same = [+"k", +"k", "k", +"m"]
first = same[0]
p same.union.size, same.uniq!, same[0].equal?(first), same.uniq!
p [+"s"].sum("") { |x| x << "u" }
p((row.sum rescue $!.class))

p told(a), a
t = +"héé"
t[-1] = "e"
p t, last_char(t)
u = "a\xffb\xffc".b
u.split("\xff".b) { |x| p x << "!" }
p u.bytes.size
p "a-b".gsub("-") { |m| m << "+" }

