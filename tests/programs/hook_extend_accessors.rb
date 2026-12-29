# フックの中の extend と、足したばかりの代入のメソッドの呼び出し（docs/decisions/2026-12-30-hook-and-body-stops.md）。
# 形は Spinel の test/（コミット 3e1072e301、MIT） の hook_extend_same_leaf_modules.rb から
module Settings
  module ClassMethods
    attr_accessor :tags
  end

  def self.included(base)
    base.extend(ClassMethods)
    base.tags = []
    base.class_eval do
        def self.options = @options || :none
        def self.options=(val)
          @options = val
        end
        self.options = { a: 1 }
      def note(x) = [x, self.class.options]
      alias_method :old_size, :size
    end
  end

  def size = 3
end

class Post
  include Settings
  def size = 7
end

class Page
  include Settings
end
Post.tags << "a"
Page.options = :page
p Post.tags, Page.tags, Post.options, Page.options
p Post.new.note(1), Page.new.note(2), Post.new.old_size, Post.new.size

