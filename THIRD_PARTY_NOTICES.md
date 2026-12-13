# Third-party notices

spinelean is released under the MIT License (see `LICENSE`). The files below are derived from third-party
works. They stay under the licenses shown here.

## Spinel

Files:

- `tests/programs/int_gcd.rb`, `tests/programs/int_gcd_open.rb` (from Spinel `builtins/integer.rb`)
- `tests/programs/date_jd.rb` (from Spinel `packages/date/date/core.rb`, a pure-Ruby port of ruby/date)
- The generated `lean/SpinelSem/FromRuby/` files and the `lean/SpinelSem/Specs/` files for these programs, which
  contain translations of the code above

Source: https://github.com/matz/spinel at commit 2814693f6e86b5c0427d9e7a0a7464eba462c64f (release 2026.10.25).
License: MIT.

```text
Copyright (c) 2024- Yukihiro Matsumoto (matz@ruby.or.jp)

Permission is hereby granted, free of charge, to any person obtaining a
copy of this software and associated documentation files (the "Software"),
to deal in the Software without restriction, including without limitation
the rights to use, copy, modify, merge, publish, distribute, sublicense,
and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
```

## CRuby

Files:

- `tests/programs/int_times.rb` (the Ruby definition of `Integer#times` in CRuby's `numeric.rb`)
- `tests/programs/date_jd.rb` (the algorithms originate in ruby/date, which is distributed under the same terms)
- The generated `lean/SpinelSem/FromRuby/` files and the `lean/SpinelSem/Specs/` files for these programs

Source: https://github.com/ruby/ruby at tag v4.0.4, and https://github.com/ruby/date.
License: the Ruby License or the 2-clause BSD License, at your option. The BSD terms follow.

```text
Copyright (C) 1993-2013 Yukihiro Matsumoto. All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions
are met:
1. Redistributions of source code must retain the above copyright
notice, this list of conditions and the following disclaimer.
2. Redistributions in binary form must reproduce the above copyright
notice, this list of conditions and the following disclaimer in the
documentation and/or other materials provided with the distribution.

THIS SOFTWARE IS PROVIDED BY THE AUTHOR AND CONTRIBUTORS ``AS IS'' AND
ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
ARE DISCLAIMED.  IN NO EVENT SHALL THE AUTHOR OR CONTRIBUTORS BE LIABLE
FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS
OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION)
HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT
LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY
OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF
SUCH DAMAGE.
```

## RubyOS

Files:

- `tests/programs/rubyos_rubyfs.rb`, `tests/programs/rubyos_rubyfs_disk.rb` (from RubyOS `lib/rubyfs.rb`, with the
  constant `SECTOR_BYTES` of `lib/ata.rb`; the changes are marked in the files)
- The generated `lean/SpinelSem/FromRuby/` files and the `lean/SpinelSem/Specs/` files for these programs, which
  contain translations of the code above

Source: https://github.com/largo/rubyos at commit 640df5928a06db1b1e6f0768fde84f2660f9be20.
License: MIT.

```text
Copyright (c) 2026 Largo

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
