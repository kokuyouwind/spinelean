# レシーバなしの呼び出しの行き先が Ruby と意味論で食い違う形（docs/decisions/2026-12-04-receiverless-calls.md）。
# トップレベルの def は Object の private メソッドになるので、Ruby が暗黙に呼ぶ名前
# （to_ary）は定義できない（puts や size は、組み込みの挙動が変わらないので、名前を変えて読む）。self のクラスが同じ名前のメソッドを持つかもしれないところ（Struct の本体の sum、モジュールの関数から
# 呼ばれる label の中の name）では、トップレベルのメソッドをレシーバなしで呼べない。レシーバなしで書くと組み込みとして読む名前
# （block_given?・proc・lambda）はクラスにも定義できない（def・attr_reader・Struct のメンバー）。組み込みの format も、
# 子のクラスが同じ名前のメソッドを持つかもしれないところ（Base の本体）ではレシーバなしで呼べない
def puts(x)
  x + 1
end

def to_ary
  [1, 2]
end

def sum(a, b)
  a + b
end

def name
  "top"
end

def label
  name
end

Point = Struct.new(:x, :y) do
  def total
    sum(x, y)
  end
end

module Names
  def self.show
    label
  end
end

class Counter
  def block_given?
    true
  end
end

class Base
  def show
    format("%d", 1)
  end
end

class Report < Base
  attr_reader :proc

  def format(a, b)
    "report"
  end
end

Pair = Struct.new(:lambda, :y)

# Ruby が値に暗黙に問い合わせる名前（Enumerable の each_slice は、相手が size に応答すれば呼ぶ）
def size(xs)
  xs.length
end

print(sum(1, 2), "\n")
print(label, "\n")
