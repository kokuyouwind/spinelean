# `keyword_init: true` の Struct に、文字列のキーで渡すメンバー（docs/decisions/2026-12-28-keyword-forms.md）
Size = Struct.new(:w, :h, keyword_init: true)

def try
  p yield
rescue ArgumentError => e
  puts e.message
end

given = { "h" => 4 }
try { Size.new(w: 1, **{ "h" => 2 }) }
try { Size.new(w: 1, **given) }
try { Size.new("w" => 1, w: 3) }
try { Size.new(**{ "q" => 2 }) }
try { Size.new(z: 1, **{ "q" => 2 }) }
