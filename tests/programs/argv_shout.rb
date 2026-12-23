# 凍結している引数に書き込もうとして、FrozenError なら写しを作って返す。任意の引数の列について出力を証明する
# （docs/decisions/2026-12-23-argv-frozen.md）
# argv:
# argv: hi hi 'a b'
# argv: あ '' -x
def shout(s)
  s << "!"
rescue FrozenError
  s + "!"
end

ARGV.each do |a|
  puts shout(a)
  puts a
end
