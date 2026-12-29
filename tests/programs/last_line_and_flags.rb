# 最後に読んだ行 `$_`、`print` の終わりの `$\`、`$VERBOSE`（docs/decisions/2026-12-29-short-forms.md）
$_ = "apple pie\n"
puts "pie" if /pie/
puts "no tart" unless /tart/
print
def scan(line)
  $_ = line
  return $~[0] if /[0-9]+/
  $_
end
p scan("room 12"), scan("none"), $_
def filled(x = ($_ = "given"), y = $_) = [x, y, $_]
p filled, filled(1), filled(1, 2)

was = $VERBOSE
$VERBOSE = nil
warn "hidden"
p $VERBOSE, $-w
$VERBOSE = was
p $VERBOSE, $DEBUG
$LOAD_PATH.unshift(File.join("lib", "extra"))

$\ = ";\n"
print "a", "b"
$stdout.print 1
puts "c"
$\ = nil
print "d\n"
