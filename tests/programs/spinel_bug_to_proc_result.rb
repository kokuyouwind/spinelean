# spinel-bug: reports/2026-12-24-to-proc-result.md
# to_proc が Proc を返さないときの TypeError の文面が、CRuby と Spinel で違う
class Broken
  def to_proc = 3
end

def give(&block) = block.call(5)

begin
  give(&Broken.new)
rescue TypeError => e
  puts e.message
end
