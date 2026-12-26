# known-diff: Spinel の Integer(io) は TypeError（CRuby は IO#to_i の番号）
# 標準出力と標準エラー出力の Integer(io)
o = $stdout
def t = (yield).inspect rescue "#{$!.class} #{$!.message}"
puts t { Integer(o) }
puts t { Integer($stderr) }
puts t { Integer(o, exception: false) }
puts t { Float(o) }
puts t { Integer(o, 10) }
puts t { Integer(o, 0) }
