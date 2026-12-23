#!/usr/bin/env ruby
# frozen_string_literal: true

# SpinelAst.program を複数のスレッドから同時に呼んでも、1つずつ読んだときと同じ AST になるかの検査。

require_relative "ast"

files = Dir[File.join(__dir__, "..", "tests", "programs", "*.rb")].sort.first(120).map { |f| [f, File.read(f)] }
abort "ast-threads-check: tests/programs にプログラムがない" if files.empty?
read = lambda do |path, src|
  JSON.generate(SpinelAst.program(src, path))
rescue StandardError => e
  "#{e.class}: #{e.message.lines.first}"
end
want = files.map { |path, src| read.call(path, src) }
bad = Array.new(4) do |k|
  Thread.new do
    order = files.each_index.to_a.rotate(31 * k) # スレッドごとに違うプログラムから始める
    order.reject { |i| read.call(*files[i]) == want[i] }.map { |i| File.basename(files[i][0]) }
  end
end.flat_map(&:value)
abort "ast-threads-check: 1つずつ読んだときと違う: #{bad.uniq.first(5).join(", ")}（#{bad.size} 回）" unless bad.empty?
puts "ast-threads-check: ok（#{files.size} 個のプログラムを4本のスレッドで読んだ）"
