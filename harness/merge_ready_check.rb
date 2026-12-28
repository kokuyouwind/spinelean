#!/usr/bin/env ruby
# frozen_string_literal: true

# harness/merge_ready.rb の検査。にせの gh に GitHub の返事を出させて流し、止まる理由（キー）と、出すメッセージを確かめる
# （docs/decisions/2026-12-28-merge-ready.md）。レビューの本文の形は、実際の PR に付いた CodeRabbit のレビューから写した。

require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
Encoding.default_external = Encoding::UTF_8

SHA = "a" * 40
OWNER = { "login" => "owner" }.freeze
RABBIT = { "login" => "coderabbitai[bot]" }.freeze
ARCHITECTURE = <<~HTML
  #### Architecture Findings

  <details><summary>Minor · 1</summary>
  <!-- actionable-architecture-row:start -->
  <!-- severity:minor -->
  <div>設計の指摘。<code>a</code></div>
  <!-- actionable-architecture-row:end -->
  </details>

HTML
INLINE = %(#### Inline Comments\n\n<ol>\n<li><a href="https://example.com/files?file=x#finding-abc123">行への指摘</a><!-- actionable-inline:00ff -->)
# 行への指摘に付く補足。同じ指摘なので数えない
CONTEXT = "<details><!-- actionable-architecture-row:start --><div>補足</div><!-- actionable-architecture-row:end --></details>"
BODY_ONLY = "<li><div><code>x.rb</code>, lines <code>3</code></div>\n<div>行に付かない指摘</div>\n<!-- cr-comment:v1:def456 --></li>\n</ol>\n"

def layout(*parts) = "<!-- actionable-findings-layout:v1 -->\n\n## Review comments\n\n#{parts.join}\n---\n<!-- autofix_checkbox_start -->\n```\nLine 1\n```\n"
def review(id, user, body, at: "2026-01-01T00:00:0#{id}Z", state: "COMMENTED") =
  { "id" => id, "user" => user, "body" => body, "submitted_at" => at, "state" => state, "commit_id" => SHA, "html_url" => "https://example.com/#{id}" }

def post(id, body, at) = { "id" => id, "user" => OWNER, "body" => body, "created_at" => at }
def run(id, status, conclusion, title) =
  { "id" => id, "status" => status, "conclusion" => conclusion, "output" => { "title" => title }, "app" => { "slug" => "coderabbitai" } }

def comment(id) = { "id" => id, "user" => RABBIT, "body" => "**Minor** · **Quick win**\n\n**行への指摘**\n\n<!-- cr-comment:v1:abc123 -->" }
def thread(id, resolved) = { "resolved" => resolved, "path" => "x.rb", "line" => 3, "comment_ids" => [id] }

DONE = run(1, "completed", "success", "Finished")
LIMITED = run(1, "completed", "neutral", "Review rate limited")

# にせの GitHub で流し、[通ったか, 止めたキー, 出力, マージのメッセージ] を返す
def merge_ready(*args, state: "open", draft: false, runs: [DONE], threads: [], comments: [], reviews: [], posts: [], env: {})
  Dir.mktmpdir do |dir|
    pr = { "state" => state, "draft" => draft, "title" => "Add x", "head" => { "sha" => SHA }, "base" => { "repo" => { "owner" => OWNER } } }
    pages = { "pulls/7" => pr, "commits/#{SHA}/check-runs" => { "check_runs" => runs }, "pulls/7/ccr/review_threads" => threads,
              "pulls/7/comments" => comments, "pulls/7/reviews" => reviews, "issues/7/comments" => posts }
    FileUtils.mkdir_p(["#{dir}/repo/harness", "#{dir}/bin"])
    FileUtils.cp(File.join(__dir__, "merge_ready.rb"), "#{dir}/repo/harness")
    File.write("#{dir}/pages.json", JSON.generate(pages.transform_keys { "repos/o/r/#{_1}" }))
    File.write("#{dir}/bin/gh", <<~RUBY)
      #!#{RbConfig.ruby}
      require "json"
      path, query = ARGV.fetch(1).split("?")
      data = JSON.parse(File.read("#{dir}/pages.json", encoding: "UTF-8")).fetch(path)
      page = query.to_s[/\\bpage=(\\d+)/, 1]
      data = data.each_slice(100).to_a.fetch(page.to_i - 1, []) if page
      puts JSON.generate(data)
    RUBY
    File.chmod(0o755, "#{dir}/bin/gh")
    system("git", "init", "-q", "#{dir}/repo", exception: true)
    system("git", "-C", "#{dir}/repo", "remote", "add", "origin", "https://example.com/o/r.git", exception: true)
    out, st = Open3.capture2e({ "PATH" => "#{dir}/bin:#{ENV.fetch("PATH")}" }.merge(env), RbConfig.ruby, "harness/merge_ready.rb", "7", *args, chdir: "#{dir}/repo")
    file = out[%r{commit_message=@(\S+)}, 1]
    [st.success?, out.scan(/^  止める (\S+): /).flatten, out, (File.read("#{dir}/repo/#{file}") if file)]
  end
end

def expect(name, keys, *args, says: nil, message: nil, **github)
  ok, stopped, out, written = merge_ready(*args, **github)
  good = ok == keys.empty? && stopped == keys && (says.nil? || out.include?(says)) && (message.nil? || written == message)
  good &&= out.include?("-f sha=#{SHA} ") == ok
  abort "FAIL #{name}: #{keys} で止まるはずが #{stopped}\n#{out}\n#{written}" unless good
  puts "ok   #{name}"
end

HOLD = review(1, OWNER, "定期レビュー（head aaaa）: 保留します。\n\nlocal-ci を待ちます。")
head = SHA[0, 8]

expect("指摘も判定もない", [], message: "Add x")
expect("未レビューは止めずに知らせる", [], runs: [LIMITED], says: "未レビュー（Review rate limited）",
                                  message: "Add x\n\nMerge-ready notes:\n- CodeRabbit did not review #{head}")
expect("レビュー中", ["coderabbit:#{head}"], runs: [run(1, "in_progress", nil, "Reviewing")])
expect("レビュー待ち", ["coderabbit:#{head}"], runs: [run(1, "queued", nil, "Review queued")])
expect("レビューがまだ始まっていない", ["coderabbit:#{head}"], runs: [])
expect("上限の後に頼み直したレビューの途中", ["coderabbit:#{head}"], runs: [run(2, "in_progress", nil, "Reviewing"), LIMITED])
expect("行への指摘は、解決済みになっていないものだけ", ["thread:12"], comments: [comment(11), comment(12)], threads: [thread(11, true), thread(12, false)])
expect("101件目の行への指摘", ["thread:101"], comments: (1..101).map { comment(_1) }, threads: (1..101).map { thread(_1, _1 != 101) })
expect("行にも出ている指摘は、本文では数えない", [], comments: [comment(11)], threads: [thread(11, true)],
                                          reviews: [review(1, RABBIT, layout(INLINE, CONTEXT, "</li>\n</ol>\n"))])
expect("本文だけの設計の指摘", ["review:1"], reviews: [review(1, RABBIT, layout(ARCHITECTURE))], says: "設計の指摘。a")
expect("本文だけの、行に付かない指摘", ["review:1"], comments: [comment(11)], threads: [thread(11, true)],
                                       reviews: [review(1, RABBIT, layout(INLINE, "</li>\n", BODY_ONLY))], says: "指摘 1 件")
expect("行へのコメントが付かなかった指摘", ["review:1"], reviews: [review(1, RABBIT, layout(INLINE, "</li>\n</ol>\n"))], says: "- 行への指摘")
expect("ほかの人が写した目印では、本文の指摘を消さない", ["review:1"], comments: [comment(11).merge("user" => OWNER)], threads: [thread(11, true)],
                                                       reviews: [review(1, RABBIT, layout(INLINE, "</li>\n</ol>\n"))])
expect("承認と一緒に書かれた本文だけの指摘", ["review:1"], reviews: [review(1, RABBIT, layout(ARCHITECTURE), state: "APPROVED")])
expect("人の承認の本文は指摘とみなさない", [], reviews: [review(1, { "login" => "someone" }, "LGTM", state: "APPROVED")])
expect("形の変わったレビューは通さない", ["review:1"], reviews: [review(1, RABBIT, "## Findings\n\n新しい形")], says: "読み取れない")
expect("中身を数えられないレビューも通さない", ["review:1"], reviews: [review(1, RABBIT, layout("#### Other\n"))], says: "読み取れない")
expect("続きのレビューと、返事のレビューは数えない", [], reviews: [review(1, RABBIT, "**Review continued from previous batch...**"), review(2, RABBIT, ""), review(3, OWNER, "")])
expect("最新の判定が保留", ["hold:1"], reviews: [HOLD])
expect("保留の後にマージするに変わった", [], reviews: [HOLD, review(2, OWNER, "定期レビュー（head aaaa）: 通過、マージします。")])
expect("マージするの後に保留に変わった", ["hold:2"], reviews: [review(1, OWNER, "定期レビュー（head aaaa）: マージします。"), review(2, OWNER, "定期レビュー（head aaaa）：保留します（前回の通過判定を更新）。")])
expect("コメントの訂正で保留に変わった", ["hold:9"], reviews: [review(1, OWNER, "定期レビュー（head aaaa）: 通過、マージします。")],
                                          posts: [post(9, "訂正（head aaaa）: レビュー自体は通過ですが、マージは保留します。", "2026-01-01T00:00:05Z")])
expect("読み取れない判定は通さない", ["hold:1"], reviews: [review(1, OWNER, "定期レビュー（head aaaa）: 変更をすべて確認しました。")])
expect("書き出しの違う保留のレビュー", ["hold:2"], reviews: [review(1, OWNER, "定期レビュー（head aaaa）: マージします。"), review(2, OWNER, "保留")])
expect("書き出しの違う保留のコメント", ["hold:9"], reviews: [review(1, OWNER, "定期レビュー（head aaaa）: マージします。")], posts: [post(9, "保留します。", "2026-01-01T00:00:05Z")])
expect("判定のないレビューは通さない", ["hold:1"], reviews: [review(1, OWNER, "変更をすべて確認しました。")])
expect("判定でないコメントは見ない", [], reviews: [review(1, OWNER, "定期レビュー（head aaaa）: マージします。")], posts: [post(9, "定期レビューの保留の理由は済ませました。", "2026-01-01T00:00:05Z")])
expect("理由を書いて通す", [], "--accept", "hold:1=local-ci has passed since", reviews: [HOLD],
                       message: "Add x\n\nMerge-ready notes:\n- hold:1: local-ci has passed since")
expect("前の判定への理由では、新しい判定は通らない", ["hold:2"], "--accept", "hold:1=local-ci has passed", reviews: [HOLD, review(2, OWNER, "定期レビュー（head aaaa）: 保留します。")])
expect("1つの理由でいくつか通す", [], "--accept", "thread:11,thread:12=Fixed in a later PR", comments: [comment(11), comment(12)], threads: [thread(11, false), thread(12, false)])
expect("文字コードの設定がない環境", ["hold:1"], "--accept", "x=理由", reviews: [HOLD], env: { "LC_ALL" => "C" })

# 通しも、止める理由の一覧も出さずに終わるもの
{ "理由のない --accept" => [["--accept", "hold:1="], { reviews: [HOLD] }, "--accept は"], "閉じた PR" => [[], { state: "closed" }, "開いていない"],
  "スレッドの一覧に欠けがある" => [[], { comments: [comment(11)] }, "どのスレッドにもない"] }.each do |name, (args, github, says)|
  ok, stopped, out, = merge_ready(*args, **github)
  abort "FAIL #{name}\n#{out}" if ok || stopped.any? || !out.include?(says)
  puts "ok   #{name}"
end
puts "merge-ready-check: ok"
