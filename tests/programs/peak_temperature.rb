# 2回の測定の高いほうを返します。機械が "error" のような文字を記録していると、数と文字列は比べられないので、
# `max` は ArgumentError になります。そのときは "unknown" を返します。
def peak(first, second)
  readings = [first, second]
  readings.max
rescue ArgumentError
  "unknown"
end

p peak(21, 25)
p peak(21, "error")
p peak("error", 25)
