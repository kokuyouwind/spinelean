# rescue の節を throw・StopIteration で抜けたあとの $!（docs/decisions/2026-12-22-exception-cause.md）。
# CRuby は節を抜けると $! を戻し、Spinel は残す
# spinel-bug: reports/2026-12-22-errinfo-after-throw.md
catch(:t) do
  begin
    raise "a"
  rescue
    throw :t
  end
end
p $!
loop do
  begin
    raise "b"
  rescue
    raise StopIteration
  end
end
p $!
# rescue の節の中で起きた例外を、ensure の return で捨てる
def f
  begin
    raise "c"
  rescue
    begin
      raise "d"
    ensure
      return 5
    end
  end
end
p f
p $!
