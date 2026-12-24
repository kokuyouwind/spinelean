s = +"ab"
t = Thread.new { s[0] }
s[0] = "z"
p t.value
