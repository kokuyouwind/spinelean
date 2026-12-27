# 組み込みの例外クラスの initialize を置き換える（docs/decisions/2026-12-27-core-reopen-forms.md）
class StandardError
  def initialize(m = "dflt") = super("S[#{m}]")
end
class ArgumentError
  def initialize(m = "arg") = super("A[#{m}]")
end
def boom(k) = k == 0 ? Integer("zz") : k == 1 ? raise("one") : k == 2 ? raise(ArgumentError) : k == 3 ? [1].fetch(9) : k == 4 ? { a: 1 }.fetch(:b) : k == 5 ? nil + 1 : k == 6 ? "a" + 1 : k == 7 ? raise(TypeError, "own") : k == 8 ? raise(ArgumentError.new("q")) : 1 / 0
10.times do |k|
  begin
    boom(k)
  rescue ArgumentError => e
    puts "arg #{e.class} #{e.message}"
  rescue => e
    puts "std #{e.class} #{e.message}"
  end
end

# 捕まえた例外を、ほかの例外を捕まえた後で投げ直す
begin
  begin
    boom(0)
  rescue => e
    puts e.message
    begin
      boom(9)
    rescue
      puts "inner"
    end
    raise
  end
rescue => e
  puts "again #{e.message}"
end
begin
  begin
    boom(0)
  rescue => e
    raise e
  end
rescue => e2
  puts "again #{e2.message}"
end
p StandardError.new.message, KeyError.new.message, FrozenError.new("z").message
raise ArgumentError, "end"
