# 引数で処理が分かれるコマンド。任意の引数の列について出力を証明する（docs/decisions/2026-12-23-argv-theorems.md）
# 引数なしなら使い方、1つ目が -c なら残りの引数の数、ほかは引数を1行ずつ
# argv:
# argv: -c
# argv: -c a 'b c' -c
# argv: あ '' -c "a\\n"
if ARGV.empty?
  puts "usage: argv_command [-c] WORD..."
elsif ARGV.first == "-c"
  ARGV.shift
  puts ARGV.size
else
  ARGV.each { |a| puts a }
end
