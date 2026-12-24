# spinel-refuses: 固定した版の Spinel は、式展開や each の変数で決まる名前の define_method をクラスの関数の中で断る
# ブロックが覚えた変数は、呼び出しごとに1つで、オブジェクトの間で共有される（docs/decisions/2026-12-24-define-method.md）
class Counter
  def self.counter(name, start = 10)
    n = start
    define_method("#{name}_inc") { n += 1 }
    define_method("#{name}_now") { n }
  end

  def self.flags(*names) = names.each { |f| define_method("#{f}?") { f == :on } }
end

class Page < Counter
  counter :views
  counter :likes, 100
  flags :on, :off
end

a = Page.new
b = Page.new
a.views_inc
b.views_inc
p a.views_now, b.views_now, a.likes_inc, a.likes_now
p a.on?, a.off?
