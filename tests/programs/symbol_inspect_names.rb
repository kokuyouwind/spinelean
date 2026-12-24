# 識別子の形でない Symbol の inspect と、Hash のキーの表示（docs/decisions/2026-12-24-binary-keys-symbols.md）
p :+, :"a b", :@v, :@@w, :$x, :[], :[]=, :!, :"", :"9", :"a#b", :"#{1}x", :"\n", :"a\"b"
h = { "a b": 1, "+": 2, "x-y": 3, :@v => 4, "a?": 5, "b=": 6 }
p h, h[:"a b"], h[:+]
%i[+ - == a].each { |s| p s, s.to_s }
case :"a b"
when :+ then puts "no"
when :"a b" then puts "yes"
end
p [:<=>, :===, :=~, :!~, :**, :+@, :~, :`, :%, :&, :|, :^]
p({ "@a": 1, "$b": 2, "é": 3, "é c": 4 })
S = Struct.new(:a)
p S.new(:"x y")
puts "#{:"q r"} #{[:"q r"]}"
begin; h.fetch(:"no no"); rescue KeyError => e; puts e.message; end
p "a b".to_sym, "+".to_sym, "".to_sym, "@v".to_sym, "9a".to_sym, "é b".to_sym, "a\nb".to_sym, "\x01".to_sym, "é\x01".to_sym
p h, h.keys
puts h.to_s
p({}.fetch("a\"b", 1))
p :$1, :"$01", :$-w, :"$-ww", :"[]?", :"a!=", :é, :"é b", :"\x01", :"é\x01"
