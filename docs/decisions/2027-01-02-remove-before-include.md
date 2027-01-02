# 後で混ぜるモジュールにだけ同じ名前があるときの remove_method（2027-01-02）

main の全体チェックで種を変えて流した `harness/method_table_check.rb`（種 10216）で、書き換えの前後で例外の文が違うプログラムが見つかった。

```ruby
class C < P
  def g = 5
  puts "x"
  remove_method :g
end
C.new.g      # CRuby は「undefined method 'g' for an instance of C」
class C
  include M  # M は g を持つ
end
```

`remove_method` は、上のクラスやモジュールに同じ名前があれば `def g(...) = super` に書き換える。後で `include` するモジュールや `prepend` したモジュールも「上」に数えていたので、
届く先のない `super` になり、文が「super: no superclass method 'g' …」に変わっていた。意味論はこの `super` を対象外で止めるので、違う結果を出してはいなかった。

決めたこと: 取り消した所でもう `super` が届く形だけを書き換える。ほかは読まない。上のクラスやモジュールをたどるときも、その所より前に混ぜたものだけを数える。`extend` したものは数えない。
