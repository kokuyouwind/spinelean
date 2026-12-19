# spinel-bug: reports/2026-12-19-marshal-load-bad-data.md
# 途中で切れたバイトの Marshal.load は CRuby では ArgumentError（marshal data too short）、版が 4.8 より新しいものは TypeError。
# Spinel は前者で「unsupported type in Marshal.load」を出して止まり、後者は例外にしない。
begin
  Marshal.load("\x04\x09i\x06")
rescue TypeError => e
  puts "TypeError"
end
begin
  Marshal.load("\x04\b[\a")
rescue ArgumentError => e
  puts e.message
end
