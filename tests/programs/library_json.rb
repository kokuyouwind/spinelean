# JSON.generate・to_json・JSON.parse（docs/decisions/2026-12-23-library-rewrite.md）
require "json"

data = JSON.parse('{"name": "miku", "tags": ["a", "b\n"], "n": -12, "ok": true, "none": null, "nested": {"x": [1, []]}}')
p data
puts data["tags"].size, data["nested"]["x"][0]
puts JSON.generate(data)
puts data.to_json, [1, "q\"", :s, nil, 1.5].to_json, "x".to_json
p JSON.parse('{"a": {"b": 1}}', symbolize_names: true)
puts JSON.pretty_generate({"a" => [1, 2], "b" => {}, "c" => []})
