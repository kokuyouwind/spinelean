# 開いた後に、名前の文字列を書き換える・凍結する（docs/decisions/2027-01-01-argument-rest-stops.md）
require "tmpdir"
NAME = "a.txt".freeze
Dir.mktmpdir do |d|
  Dir.chdir(d) do
    File.write(NAME, "a\nbb\n")
    s = +"a.txt"
    f = File.open(s)
    s << "z"
    p f.path, s, s.freeze.frozen?, NAME.frozen?
    lines = [f.gets, f.gets].freeze
    p lines, lines.frozen?
    f.close
  end
end
