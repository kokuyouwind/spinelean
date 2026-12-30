# 開いたクラスの中の、レシーバのない呼び出しと `self.f`。同じ名前のトップレベルの def と呼び分ける
def shout(v) = "top #{v}"
def low(v) = "low #{v}"

class Integer
  def shout(v) = "own #{v}"
  def louder = shout(self)
end

class Float
  def loud = shout(self)
  def named = self.shout(1)
end

class String
  def loud = shout(self) + low(self)
end

class Plain
  def own = self.low(2)
  def bare = [self.low(3), low("x")]
end

p 3.louder, 2.5.loud, 2.5.named, "a".loud
p Plain.new.own, Plain.new.bare
p shout(0)
