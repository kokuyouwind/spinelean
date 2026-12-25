# frozen_string_literal: true

# ファイルと IO::Buffer の代わりのクラスで見つけた誤りの、小さいプログラム。`#---` で区切る。
# harness/file_stat_check.rb が、直したあとも CRuby と違う値にならないことを毎回確かめる。
FILE_FOUND = <<~'RUBY'.split(/^#---\n/).freeze
  Dir.mkdir("d")
  t = +"a"
  File.write("d/a", "A")
  File.symlink(t, "d/l")
  t.replace("b")
  p File.readlink("d/l")
  File.readlink("d/l").replace("b")
  p File.readlink("d/l")
  #---
  Dir.mkdir("d")
  f = File.open("d/a", "w")
  File.delete("d/a")
  begin
    p File.stat(f).size
  rescue Errno::ENOENT
    p :none
  end
  begin
    p File.lstat(f).size
  rescue Errno::ENOENT
    p :none
  end
  begin
    p File.ftype(f)
  rescue Errno::ENOENT
    p :none
  end
  p f.stat.size
  f.close
  #---
  Dir.mkdir("d")
  Dir.chdir("d") do
    File.write("a", "A")
    File.symlink("a", "l")
    p File.read("l")
  end
  p File.read("d/l")
  #---
  Dir.mkdir("d")
  File.symlink("missing", "d/l")
  begin
    File.open("d/l", "wx") { |f| f.write("x") }
  rescue Errno::EEXIST
    p :exist
  end
  p File.exist?("d/missing")
  #---
  Dir.mkdir("d")
  begin
    File.write("d/f", "x", perm: "bad")
  rescue TypeError => e
    puts e.message
  end
  p File.exist?("d/f")
  #---
  begin
    Dir.mkdir("d", "bad")
  rescue TypeError => e
    puts e.message
  end
  p Dir.exist?("d")
  #---
  Dir.mkdir("d")
  File.write("d/a", "abc")
  File.open("d/a", "r+") do |f|
    b = IO::Buffer.map(f)
    xs = []
    b.each_byte { |x| b.set_value(:U8, 1, 90) if xs.empty?; xs << x }
    p xs
    ys = []
    b.each(:U8) { |i, x| b.set_value(:U8, 2, 91) if ys.empty?; ys << x }
    p ys
  end
  #---
  Dir.mkdir("d")
  File.write("d/a", "")
  d = Dir.new("d")
  p d.read.nil?
  File.delete("d/a")
  Dir.rmdir("d")
  Dir.mkdir("d")
  File.write("d/a", "")
  p d.children
  #---
  Dir.mkdir("d")
  File.write("d/a", "")
  d = Dir.new("d")
  p d.children
  d.rewind
  p d.children
  #---
  b = "d"
  Dir.mkdir("d")
  p Dir.glob("*", base: b, sort: true)
  #---
  base = "d"
  Dir.mkdir(base)
  begin
    p Dir.glob("*", sort: (base = false), base: base)
  rescue TypeError => e
    puts e.message
  end
RUBY
