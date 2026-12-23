# このファイルのメソッドが Hash#merge などと同じ名前のとき、受け手が決まらない `x.merge(k: 1)`・`f(**h)`（docs/decisions/2026-12-24-own-method-keywords.md）
class Note
  def initialize(text)
    @text = text
  end

  def merge(other) = "#{@text}+#{other}"
  def fetch(key, opts = {}) = "#{key}:#{opts.size}:#{yield}"
  def update(change, *rest) = [change, rest]
end

class Pack
  def initialize(*items)
    @items = items
    puts yield(items).inspect
  end
end

def pick(i) = [{a: 1}, Note.new("n")][i]
def gather(*items) = items
def last_of(a, b = nil) = [a, b]
def made(i) = i.zero? ? {} : {i: i}
def note(x)
  puts "note #{x}"
  x
end

p pick(0).merge(b: 2), pick(1).merge(b: 2)
p pick(0).fetch(:z, c: 1), pick(1).fetch("k", c: 1) { "y" }
h = {k: 1}
e = {}
n = nil
p pick(0).merge(**h), pick(1).merge(**h), pick(0).merge(**e)
p pick(1).update(1, **h), pick(1).update(1, **e), pick(1).update(note(1), **made(note(2)), z: note(3))
p gather(1, **h), gather(1, **e), gather(1, **n), gather(**h, **e), gather(**made(0)), gather(*[1, 2], **made(3))
p last_of(1, **made(0)), last_of(1, **made(4))
copy = gather(**h)[0]
copy[:z] = 2
p h, copy
Pack.new(1, **h) { |xs| xs }
Pack.new(1, **e) { |xs| xs.size }
begin
  pick(1).merge(**e)
rescue ArgumentError => err
  puts err.message
end
