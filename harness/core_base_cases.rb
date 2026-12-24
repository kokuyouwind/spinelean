# frozen_string_literal: true

# core_base_check.rb が、乱数で作るプログラムの前に必ず比べるプログラム。乱数では当たりにくい形を、1つの誤りに1本ずつ並べる
CORE_BASE_CASES = [
  <<~'RUBY',
    class B < BasicObject
      def is_a?(k) = false
    end
    x = B.new
    begin; p x.class; rescue NoMethodError; puts "nm"; end
  RUBY
  <<~'RUBY',
    class B < BasicObject
      def raise(*args) = 7
    end
    begin; p B.new.inspect; rescue NoMethodError; puts "nm"; end
  RUBY
  <<~'RUBY',
    class B < BasicObject
      def emit = puts(1)
    end
    class C < B
      def puts(v) = v
    end
    p C.new.emit
    begin; B.new.emit; rescue NoMethodError; p :nm; end
  RUBY
  <<~'RUBY',
    class S < String
      def inspect = "S!"
    end
    a = []
    a << a
    p a
    p S.new("x").inspect
  RUBY
  <<~'RUBY',
    class N < Numeric
      def /(other) = 5
      def -(other) = 7
      def %(other) = 99
    end
    p N.new.divmod(2)
  RUBY
  <<~'RUBY',
    class R < Range
      def each
        yield 9
        self
      end
      def to_a = [99]
    end
    p R.new(1, 2).entries
  RUBY
  <<~'RUBY',
    class N < Numeric; end
    x = nil
    p x&.is_a?(Numeric), x&.kind_of?(Numeric)
    class R < Range; end
    p x&.is_a?(Range)
  RUBY
  <<~'RUBY',
    class B < BasicObject; end
    x = B.new
    begin; x.tap(k: puts("arg")); rescue NoMethodError; puts "nm"; end
  RUBY
  <<~'RUBY',
    class R < Range
      def pick = [10, 20, 30][self]
    end
    p R.new(0, 1).pick
  RUBY
  <<~'RUBY',
    class A < Array
      alias put []=
    end
    a = A.new([1, 2, 3])
    a.put(0, 2, [8])
    p a
  RUBY
  <<~'RUBY',
    class S < String
      def extra = 1
    end
    s = S.new("a")
    h = {s => 1}
    p h.keys.first.frozen?
    s.replace("b")
    p h.keys
  RUBY
  <<~'RUBY',
    def next_block
      puts :block
      proc { |i| i }
    end
    class A < Array
      def initialize
        super(2, &next_block)
      end
    end
    p A.new
  RUBY
  <<~'RUBY',
    class S < String
      def dig(k) = 42
    end
    p [S.new("x")].dig(0, 0)
  RUBY
  <<~'RUBY',
    class Name < String
      def ==(o) = true
    end
    class Mutator
      def initialize(a) = @a = a
      def ==(o)
        @a << Name.new("x") if @a.size < 3
        false
      end
    end
    a = []
    a << Mutator.new(a)
    p a.include?(:needle)
  RUBY
  <<~'RUBY',
    class A < Array; attr_reader :tag; end
    begin; p A.new.tag(1); rescue ArgumentError => e; puts e.message; end
  RUBY
  <<~'RUBY',
    class A < Array
      def ==(o) = false
    end
    i = {1 => 2}.compare_by_identity
    n = {1 => 2}
    p i == n, n == i, {}.compare_by_identity == {}
    p A.new == []
  RUBY
  <<~'RUBY',
    class S < String
      def ==(o) = true
    end
    s = S.new("x")
    xs = [s]
    LIST = xs
    p LIST.include?("zz")
  RUBY
  <<~'RUBY',
    class B < BasicObject; end
    b = B.new
    K = b
    begin; p K.class; rescue NoMethodError; puts "nm"; end
    begin; p K.nil?; rescue NoMethodError; puts "nm"; end
  RUBY
  <<~'RUBY',
    class S < String
      def set(v) = @x = v
      def get = @x
    end
    s = S.new("a")
    h = {s => 1}
    s.set(5)
    p h.keys.first.get
  RUBY
  <<~'RUBY',
    class R < Range
      def include?(v) = false
      def ==(o) = o.is_a?(R)
    end
    p R.new(1, 3).member?(3), R.new(1, 3).include?(3)
  RUBY
].freeze
