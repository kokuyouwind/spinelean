# Ruby が暗黙に呼ぶフックのうち、意味論が呼ばないもの（`self.prepended` など）。黙って無視せずに読まない
module Hook
  def self.prepended(base)
    puts "prepended"
  end

  def self.helper(x)
    x + 1
  end
end

class Base
  def self.method_removed(name)
    puts "removed"
  end
end

class A < Base
  include Hook
end

p Hook.helper(1)
