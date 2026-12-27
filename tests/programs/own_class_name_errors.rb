# spinel-bug: reports/2026-12-27-own-class-name-in-no-method-error.md
# NoMethodError の文は、クラスの名前を、クラスの `name` に聞いて書く（docs/decisions/2026-12-27-runtime-calls.md）。
class Plain
  def self.name = "Shown"
end
class Below < Plain; end
class Usual; end

def ask(o, m) = o.public_send(m)

[Plain.new, Below.new, Usual.new].each do |o|
  ask(o, :zip)
rescue NoMethodError => e
  puts e.message
end
