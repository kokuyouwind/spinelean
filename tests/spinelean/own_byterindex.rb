# 自作のクラスの関数にもある名前（byterindex）に、正規表現を渡して `$1` を読む。文字列のメソッドか決まらないので読まない（docs/decisions/2026-12-25-class-value-calls.md）
class Finder
  def self.byterindex(*args) = [:cls, args.size]
end

p "a-b".byterindex(/(a|b)/, 2), $1
found = Finder
p(found.byterindex(/(a|b)/, 2))
