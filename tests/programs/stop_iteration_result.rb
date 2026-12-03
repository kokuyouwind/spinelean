# 段階56: StopIteration#result と、値を使う位置の loop
# loop は StopIteration で終わると、その result（next なら each の値）を返す
def drain(e)
  loop { e.next }
end

p drain([1, 2, 3].each)
p drain((1..3).each)
p drain(3.times)
p drain(1.upto(3))
p drain(5.downto(4))
p drain("ab".each_char)
p drain([7, 8].each.with_index(1))
p drain([7, 8].each_with_index)
p drain([].each)

# rescue で受け取った StopIteration の result とメッセージ。終わった Enumerator は同じ result の StopIteration を起こし続ける
def results(e)
  e.next
  e.next
  out = []
  2.times do
    begin
      e.next
    rescue StopIteration => x
      out << x.result
      out << x.message
    end
  end
  out
end

p results([1, 2].each)

# peek の StopIteration も同じ
def peek_result(f)
  f.next
  f.next
  begin
    f.peek
  rescue StopIteration => y
    y.result
  end
end

p peek_result((1..2).each)

# loop の中で受け取って起こし直しても result は変わらない
def reraise(g)
  loop do
    begin
      g.next
    rescue StopIteration => z
      raise z
    end
  end
end

p reraise([4, 5].each)

# raise StopIteration で終わった loop の値は nil、break なら break の値
p(loop { raise StopIteration })
p(loop { raise StopIteration, "stop" })

def first_big(h)
  loop do
    x = h.next
    break x * 2 if x > 15
  end
end

p first_big([10, 20, 30].each)
