# spinel-bug: reports/2026-12-01-hash-map-add-key.md
# 段階18: Hash の map・sum は each と同じく Hash を回すので、ブロックの中で新しいキーを足すと RuntimeError
# （can't add a new key into hash during iteration）。Spinel は例外にせずキーを足す。CRuby と Lean の両モードは RuntimeError で終わる
h = {1 => 2}
h.map { |k, v| h[5] = 1 }
puts h.size
