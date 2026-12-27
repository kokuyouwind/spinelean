# 組み込みのクラスとモジュールの名前を書いて呼ぶメソッド（docs/decisions/2026-12-27-core-calls.md）
def try
  p yield
rescue TypeError, ArgumentError, NoMethodError, Math::DomainError => e
  puts "#{e.class}: #{e.message}"
end

class Row; end

class Logger
  def format(line) = line.size
  def run = [format("abc"), Kernel.format("%05d", 42)]
end

try { Integer.sqrt(10**20 + 1) }
try { Integer.sqrt(24.9) }
try { Integer.sqrt(-1) }
try { Complex.polar(2, Math::PI) }
try { Complex.rect(1, 2.5) }
try { Array[*[1, 2], 3] }
try { Array.try_convert("ab") }
try { Hash[[[:a, 1], [:b]]] }
try { Hash[[[1, 2, 3]]] }
try { Regexp.linear_time?(/a+b*/) }
try { Regexp.linear_time?(/(a)\1/) }
try { Regexp.linear_time?(/(?<n>x)(?=(a))/) }
try { Encoding.find("binary") }
try { Encoding.find("nope") }
try { Encoding.default_external }
try { Integer.allocate }
try { Rational.allocate }
try { Warning[:deprecated] }
try { Warning[:deprecated] = 3 }
try { Warning[:deprecated] }
try { Warning[:unknown] }
try { Row.eql?(Row) }
try { Kernel.format("%03d|%s", 7, "x") }
try { Kernel.Integer("0x1f", 16) }
try { Logger.new.run }
