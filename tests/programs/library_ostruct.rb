# OpenStruct（docs/decisions/2026-12-23-library-rewrite.md）
require "ostruct"

conf = OpenStruct.new(name: "miku", "size" => 158)
p conf
puts conf.name, conf.size
p conf.missing
conf.color = "green"
conf[:size] = conf.size + 1
p conf[:size], conf["color"]
p conf.to_h
p conf == OpenStruct.new(name: "miku", size: 159, color: "green")
conf.delete_field(:color)
puts conf
p conf.color
