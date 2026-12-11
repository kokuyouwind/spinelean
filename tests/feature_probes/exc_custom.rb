class MyErr < StandardError
end
begin
  raise MyErr, "boom"
rescue MyErr => e
  puts e.message
end
