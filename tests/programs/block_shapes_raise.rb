# 例外を渡さない `raise` と、中身のわからない引数の `raise`（docs/decisions/2026-12-29-block-shapes.md）
def shown
  yield
rescue StandardError => e
  puts "#{e.class}: #{e.message}"
end

def again(*args, &block) = raise(*args, &block)

shown { raise(cause: RuntimeError.new("inner")) }
shown { raise(code: (puts "read"; 3)) }
shown { again("text") }
shown { again(ArgumentError.new("made")) { 1 } }
[{}, { cause: nil }, { code: 1 }].each { |options| shown { raise(**options) } }

# 作ったばかりの例外の値
p NameError.new("m", :total).name, NoMethodError.new("m", :total, [1, 2]).args
