# Proc で CRuby と Spinel が違う形（意味論は CRuby に合わせる。docs/decisions/2026-12-13-proc-compose-curry.md）
# spinel-bug: reports/2026-12-13-proc-compose-parameters.md
f = proc { |v| v + 1 }
g = lambda { |v| v * 2 }
p((f << g).parameters)
p((f >> g).parameters)
p f.parameters
# spinel-bug: reports/2026-12-14-hash-to-proc-parameters.md
p({ 1 => 2 }.to_proc.parameters)
