# ブロックを書いた public_send
class Post
  def pub(x = 1) = block_given? ? yield(x) : x
  private def low = yield
end
p Post.new.public_send(:pub) { |v| [v] }
begin
  Post.new.public_send(:low) { 1 }
rescue NoMethodError => e
  puts e.message
end
