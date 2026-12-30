# 値だけの ensure のある begin の中の def と、値だけの class_eval
class Integer
  begin
    def twice = self + self
  ensure
    nil
  end
end
String.class_eval do
  begin
    def shout = upcase
  end
end
p 4.twice, "a".shout, Integer.class_eval { 3 }
