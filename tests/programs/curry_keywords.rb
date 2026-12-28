# キーワードと、渡す数を決めた curry（docs/decisions/2026-12-28-keyword-forms.md）
def try
  p yield
rescue ArgumentError, TypeError => e
  puts "#{e.class}: #{e.message}"
end

steps = [->(a, b, scale: 1) { [a, b, scale] }, proc { |a, b = 2, **o| [a, b, o] }]
two = 2

try { steps[0].curry[1][2] }
try { steps[0].curry(two)[1][2] }
try { steps[0].curry.(1, 2, 3) }
try { steps[0].curry(5) }
try { steps[0].curry("2") }
try { steps[1].curry(two).(1).(b: 3) }
try { steps[1].curry[4] }
try { steps[0].call(1, 2, scale: 3) }
try { steps[1].call(1, k: 3) }
