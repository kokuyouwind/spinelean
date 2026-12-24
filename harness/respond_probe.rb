# frozen_string_literal: true

# harness/respond_names.rb（組み込みのクラスの値とクラスそのものが、`respond_to?` に何と答えるか）を作る。
# harness/tables_check.rb が、固定した CRuby で何も読み込まずに動かす（docs/decisions/2026-12-24-respond-to.md）。

names = ->(k, pub) { (pub ? k.public_instance_methods : k.private_instance_methods + k.protected_instance_methods).map(&:to_s) }
SHOW = lambda do |own, base|
  [own[0] - base[0], own[1] - base[1], base.flatten - own.flatten].map { |ns| ns.uniq.sort }
end
OBJECT = [names.(Object, true), names.(Object, false)].freeze
CLASS = [names.(Class, true), names.(Class, false)].freeze
MODULE = [names.(Module, true), names.(Module, false)].freeze

# def で書くと、すべてのオブジェクトの private なメソッドになって、表に入る
words = ->(ns, indent) { ns.join(" ").gsub(/(.{1,#{118 - indent.size}})(?: |\z)/) { "#{indent}#{$1}\n" } }

table = lambda do |name, comment, rows|
  puts "  # #{comment}"
  puts "  #{name} = {"
  rows.each do |k, lists|
    next puts("    #{k.inspect} => [[], [], []],") if lists.all?(&:empty?)

    puts "    #{k.inspect} => ["
    lists.each { |ns| ns.empty? ? puts("      [],") : puts("      %w[\n#{words.(ns, "        ")}      ],") }
    puts "    ],"
  end
  puts "  }.freeze"
end

all = Object.constants.sort.reject { |n| Object.autoload?(n) }.map { |n| Object.const_get(n) }.grep(Module).uniq.select(&:name)
kinds = all.grep(Class).reject { |c| c <= BasicObject && !(c <= Object) } - [Object, Class, Module, Refinement]
kinds << Enumerator::Lazy
puts "# frozen_string_literal: true"
puts
puts "# CRuby の組み込みのクラスの値と、クラス・モジュールそのものが、`respond_to?` に何と答えるか。"
puts "# harness/tables_check.rb --update の生成物（harness/respond_probe.rb が、固定した CRuby を調べる）。手で編集しない。"
puts "module RespondNames"
puts "  RUBY = #{RUBY_VERSION.inspect}"
puts "  # Object・Class・Module の値が持つ、public のメソッドと、そうでないメソッド"
{ OBJECT:, CLASS:, MODULE: }.each do |n, (pub, hid)|
  puts "  #{n} = ["
  [pub, hid].each { |ns| puts "    %w[\n#{words.(ns.uniq.sort, "      ")}    ]," }
  puts "  ].freeze"
end
table.("VALUES", "クラスから、その値が Object の値に加えて持つ public のメソッド、そうでないメソッド、持たないメソッド", kinds.to_h { |k| [k.name.delete_prefix("Thread::"), SHOW.([names.(k, true), names.(k, false)], OBJECT)] })
table.("MIXED", "モジュールから、include したクラスの値に足される public のメソッドと、そうでないメソッド",
      (all - all.grep(Class) - [Kernel]).to_h { |k| [k.name.delete_prefix("Thread::"), [names.(k, true).sort, names.(k, false).sort, []]] })
table.("SELVES", "クラス・モジュールから、それ自身が Class・Module の値に加えて持つ public のメソッド、そうでないメソッド、持たないメソッド",
      (all - [BasicObject]).to_h { |k| [k.name.delete_prefix("Thread::"), SHOW.([k.public_methods.map(&:to_s), (k.private_methods + k.protected_methods).map(&:to_s)], k.is_a?(Class) ? CLASS : MODULE)] })
# `Process::Status`・`IO::Buffer` のように、ほかのクラスの中にあるものと、定数のないオブジェクト（ARGF・ENV・main）
nested = []
walk = lambda do |m|
  m.constants(false).sort.each do |c|
    next if m.autoload?(c)

    v = m.const_get(c)
    next if !v.is_a?(Module) || all.include?(v) || nested.include?(v)

    nested << v
    walk.(v)
  end
end
# RubyGems や did_you_mean の中のクラスの値は、プログラムに現れない
TOOLS = %w[Gem DidYouMean ErrorHighlight SyntaxSuggest RubyVM Monitor].freeze
all.each { |m| walk.(m) unless m == Object || TOOLS.include?(m.name) }
shown = (all.flat_map { |k| names.(k, true) + k.public_methods.map(&:to_s) } + OBJECT.flatten + CLASS.flatten + MODULE.flatten).to_h { [_1, true] }
inner = (nested.flat_map { |k| names.(k, true) + k.public_methods.map(&:to_s) } + [ARGF, ENV, TOPLEVEL_BINDING.receiver].flat_map { |o| o.public_methods.map(&:to_s) }).uniq.reject { shown[_1] }.sort
puts "  # 上のどのクラスにもなく、クラスの中のクラス（`Process::Status` など）か、ARGF・ENV が持つ public のメソッド"
puts "  INNER = %w[\n#{words.(inner, "    ")}  ].freeze"
puts "end"
