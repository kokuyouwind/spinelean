# frozen_string_literal: true

# 時間の上限は CPU 時間で数える（ほかの検査と同時に流しても、混み具合で結果が変わらないように）。眠ったままのプログラムのために、
# 経過時間もこの倍率で止める
WALL_FACTOR = 4

# CPU 時間の上限（秒）。超えると SIGXCPU で止まり、それでも動いていれば2秒後に SIGKILL で止まる
def cpu_limit(seconds) = { rlimit_cpu: [seconds.ceil, seconds.ceil + 2] }

# 経過時間の上限（timeout の 124・137）か、CPU 時間の上限で止まったか。timeout は、中のプログラムがシグナルで終わると、自分も同じシグナルで終わる
def timed_out?(status) = [124, 137].include?(status.exitstatus) || status.termsig == Signal.list["XCPU"]
