# Ruby が暗黙に呼ぶフック（`self.included` など）。意味論は呼ばないので、黙って無視せずに読まない
module Hook
  def self.included(base)
    puts "included"
  end

  def self.helper(x)
    x + 1
  end
end

class Base
  def self.inherited(sub)
    puts "inherited"
  end
end

class A < Base
  include Hook
end

p Hook.helper(1)
