# フックの中の class_eval に、条件つきの def と alias_method（docs/decisions/2026-12-30-hook-and-body-stops.md）。
# 形は Spinel の test/（コミット 3e1072e301、MIT） の hook_class_eval_conditional_singleton_def_called_in_block.rb・included_hook_alias_of_hash_method.rb から
module Settings
  module ClassMethods
    attr_accessor :tags
  end

  def self.included(base)
    base.class_eval do
      if ENV["SPINELEAN_UNSET"].nil?
        def self.options = @options || :none
        def self.options=(val)
          @options = val
        end
        self.options = { a: 1 }
      end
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
Page.options = :page
p Post.options, Page.options
p Post.new.note(1), Page.new.note(2), Post.new.old_size, Post.new.size

