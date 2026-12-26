# 差分テストの道具（harness/runners.rb）にもある、ふつうの名前のメソッドを、トップレベルに `def self.` で書く
def self.run(n)
  return { kind: "zero" } if n == 0

  { kind: "other" }
end

def self.classify(n) = run(n)[:kind]
def normalize(s) = s.strip

puts classify(0), classify(5), normalize(" a ")
