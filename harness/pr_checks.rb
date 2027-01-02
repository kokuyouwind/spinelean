#!/usr/bin/env ruby
# frozen_string_literal: true

# PR の差分に当たる検査を選ぶ（make check-pr。docs/decisions/2026-12-25-check-pr.md）。全部の検査は、main で make check が流す。
#
#   ruby harness/pr_checks.rb                    # 選んだ検査と、選んだ理由
#   ruby harness/pr_checks.rb parallel|serial    # make に渡す名前（check-diff・check-static から選んだもの／check-multi から選んだもの）
#
# いつも流すのは ALWAYS。ほかは、origin/main との分かれ目から変わったファイルで決める。
#   - 検査のプログラムか、それが読む道具を変えたら、その検査（Makefile の行を足した検査も）
#   - 書き換えのファイルを変えたら、その書き換えを試す検査（READER_CHECKS）。表にないファイルなら、表に出てくる検査を全部
#   - 意味論を動かす Lean のファイルを変えたら、check-diff と check-multi を全部
#   - Lean・Spinel・CRuby の版を変えたら、全部
# 書き換えの重なりで離れたところに響くものは、名前からは選べない。changed_programs.rb（読み方が変わったプログラム）と rewrite-mix-check が
# 拾い、残りは main の make check が拾う

require "open3"
Encoding.default_external = Encoding::UTF_8

class PrChecks
  ROOT = File.expand_path("..", __dir__)
  GROUPS = { "check-diff" => :parallel, "check-static" => :parallel, "check-multi" => :serial }.freeze
  # check-static の全部と、これ
  ALWAYS = %w[changed-programs fuzz-smoke harness known-differences-check rewrite-mix-check spinelean-smoke-ro].freeze
  CLI = %w[gem-check project-check spinelean-add-check].freeze
  PINS = %w[lean/lean-toolchain lean/lakefile.toml lean/lake-manifest.json .github/workflows/check.yml].freeze
  # 読む側のファイル（harness/ からの名前）と、それを試すランダム検査（検査のプログラムの中で、その書き換えがよく働いたもの）。1行に1つ、名前の順。
  # 空の行は、テストプログラム集だけが試すもの
  READER_CHECKS = {
    "ast_address.rb" => %w[object-key-check object-method-check],
    "ast_block_pass.rb" => %w[block-passing-check block-value-check builtin-block-check instance-exec-check],
    "ast_block_twin.rb" => %w[block-value-check object-order-check],
    "ast_class_body.rb" => %w[body-check class-value-check],
    "ast_growth.rb" => %w[int-growth-check],
    "ast_implicit.rb" => %w[core-stop-check implicit-name-check implicit-table-check instance-exec-check mark-stop-check],
    "ast_instance_exec.rb" => %w[instance-exec-check],
    "ast_pattern.rb" => %w[case-eq-check object-key-check short-form-check],
    "ast_private.rb" => %w[missing-method-check object-method-check own-name-check],
    "ast_regexp.rb" => %w[last-match-check regexp-check regexp-syntax-check],
    "class_world.rb" => %w[world-check],
    "exception_identity.rb" => %w[argument-rest-check error-fields-check object-identity-check],
    "exception_names.rb" => %w[argument-rest-check error-fields-check exception-range-check],
    "fresh_strings.rb" => %w[freeze-check object-identity-check str-edit-check str-sym-check string-form-check string-identity-check],
    "library_sources/block_calls.rb" => %w[argument-rest-check block-form-check],
    "library_sources/core_calls.rb" => %w[core-call-check late-call-check],
    "library_sources/core_data.rb" => %w[struct-base-check],
    "library_sources/core_numeric.rb" => %w[core-base-check],
    "library_sources/core_range.rb" => %w[core-base-check],
    "library_sources/core_struct.rb" => %w[struct-base-check],
    "library_sources/date.rb" => %w[library-check],
    "library_sources/directories.rb" => %w[directory-check],
    "library_sources/env.rb" => %w[env-check],
    "library_sources/files.rb" => %w[argument-rest-check block-stop-check directory-check file-check file-form-check file-stat-check io-buffer-check socket-check],
    "library_sources/format.rb" => %w[format-directives-check],
    "library_sources/io_buffer.rb" => %w[io-buffer-check thread-file-stop-check],
    "library_sources/json.rb" => %w[],
    "library_sources/lazy.rb" => %w[small-forms-check],
    "library_sources/marshal.rb" => %w[marshal-object-check],
    "library_sources/ostruct.rb" => %w[],
    "library_sources/pack.rb" => %w[pack-check],
    "library_sources/process.rb" => %w[clock-value-check],
    "library_sources/random.rb" => %w[object-key-check random-value-check],
    "library_sources/range_values.rb" => %w[object-key-check range-value-check],
    "library_sources/small_calls.rb" => %w[small-forms-check],
    "library_sources/sockets.rb" => %w[socket-check],
    "library_sources/stdio.rb" => %w[file-form-check stream-check],
    "library_sources/strscan.rb" => %w[],
    "library_sources/sync.rb" => %w[sync-check],
    "library_sources/time.rb" => %w[clock-value-check time-value-check],
    "nested_eq.rb" => %w[implicit-name-check object-identity-check object-key-check value-key-check],
    "repeated_procs.rb" => %w[proc-equality-check],
    "required_files.rb" => %w[required-files-check],
    "source_rewrite_added_methods.rb" => %w[fiber-check io-buffer-check socket-check thread-check thread-file-stop-check],
    "source_rewrite_alias_copies.rb" => %w[definition-check rewrite-mix-check],
    "source_rewrite_anonymous_records.rb" => %w[anonymous-record-check],
    "source_rewrite_awaited_threads.rb" => %w[file-check sync-check thread-check thread-file-stop-check],
    "source_rewrite_bindings.rb" => %w[class-statement-check],
    "source_rewrite_blank_slate.rb" => %w[core-base-check error-fields-check stop-condition-check],
    "source_rewrite_block_arguments.rb" => %w[block-argument-check block-passing-check],
    "source_rewrite_block_call_forms.rb" => %w[block-shape-check],
    "source_rewrite_block_calls.rb" => %w[argument-rest-check block-form-check],
    "source_rewrite_block_delivery.rb" => %w[block-delivery-check block-shape-check block-value-check],
    "source_rewrite_bodies.rb" => %w[body-check define-method-check],
    "source_rewrite_body_constants.rb" => %w[class-body-check],
    "source_rewrite_body_objects.rb" => %w[class-form-check],
    "source_rewrite_builtin_keywords.rb" => %w[builtin-keyword-check copy-check helper-check mark-stop-check misfit-call-check],
    "source_rewrite_call_breaks.rb" => %w[block-shape-check],
    "source_rewrite_capital_names.rb" => %w[definition-check],
    "source_rewrite_case_eq.rb" => %w[case-eq-check core-base-check],
    "source_rewrite_changed_constants.rb" => %w[namespace-check short-form-check],
    "source_rewrite_class_blocks.rb" => %w[keyword-box-check mark-stop-check],
    "source_rewrite_class_enumerable.rb" => %w[eval-body-check generator-check],
    "source_rewrite_class_names.rb" => %w[core-call-check definition-rest-check],
    "source_rewrite_class_new.rb" => %w[anonymous-record-check builtin-block-check class-form-check],
    "source_rewrite_class_statements.rb" => %w[class-statement-check],
    "source_rewrite_class_texts.rb" => %w[keyword-form-check reflection-call-check],
    "source_rewrite_class_tree.rb" => %w[core-call-check],
    "source_rewrite_class_values.rb" => %w[builtin-block-check class-call-check],
    "source_rewrite_class_variables.rb" => %w[class-statement-check namespace-check],
    "source_rewrite_class_writer.rb" => %w[own-operator-check],
    "source_rewrite_clock.rb" => %w[clock-value-check],
    "source_rewrite_coerce.rb" => %w[implicit-method-check own-name-check],
    "source_rewrite_const_missing.rb" => %w[class-statement-check namespace-check],
    "source_rewrite_constant_blocks.rb" => %w[constant-block-check],
    "source_rewrite_constant_lookups.rb" => %w[constant-lookup-check definition-rest-check mark-stop-check namespace-check reflection-check],
    "source_rewrite_convert.rb" => %w[convert-check core-stop-check implicit-name-check mark-stop-check misfit-call-check],
    "source_rewrite_copies.rb" => %w[copy-check last-match-check self-redefine-check],
    "source_rewrite_core.rb" => %w[block-shape-check constant-block-check core-base-check core-class-check core-inheritance-check core-reopen-check core-stop-check implicit-method-check mark-stop-check misfit-call-check plain-form-check splat-super-check stop-condition-check],
    "source_rewrite_core_bases.rb" => %w[core-base-check core-stop-check],
    "source_rewrite_core_calls.rb" => %w[core-call-check],
    "source_rewrite_core_constants.rb" => %w[core-reopen-check],
    "source_rewrite_core_equals.rb" => %w[core-reopen-check stop-condition-check],
    "source_rewrite_core_evals.rb" => %w[core-inheritance-check],
    "source_rewrite_core_facts.rb" => %w[core-reopen-check core-stop-check implicit-method-check],
    "source_rewrite_core_init.rb" => %w[core-reopen-check core-stop-check],
    "source_rewrite_core_ivars.rb" => %w[core-reopen-check core-stop-check implicit-method-check],
    "source_rewrite_core_mixins.rb" => %w[core-reopen-check],
    "source_rewrite_core_prepends.rb" => %w[core-reopen-check],
    "source_rewrite_core_sends.rb" => %w[runtime-send-check],
    "source_rewrite_core_singleton.rb" => %w[core-class-check core-reopen-check core-stop-check stop-condition-check],
    "source_rewrite_core_subclass.rb" => %w[core-base-check core-class-check core-inheritance-check core-reopen-check core-stop-check implicit-method-check],
    "source_rewrite_core_traps.rb" => %w[core-reopen-check implicit-method-check],
    "source_rewrite_core_view.rb" => %w[core-reopen-check implicit-method-check],
    "source_rewrite_counts.rb" => %w[keyword-call-check keyword-form-check],
    "source_rewrite_cursors.rb" => %w[block-stop-check generator-check],
    "source_rewrite_data_bases.rb" => %w[struct-base-check],
    "source_rewrite_data_splat.rb" => %w[argument-form-check argument-rest-check keyword-box-check],
    "source_rewrite_define_method.rb" => %w[define-method-check],
    "source_rewrite_defined.rb" => %w[fixed-code-check reflection-call-check],
    "source_rewrite_dispatch.rb" => %w[block-stop-check constant-block-check constant-lookup-check enum-name-check helper-check reflection-check],
    "source_rewrite_dynamic_defs.rb" => %w[class-stop-check core-stop-check definition-check hook-body-check splat-super-check],
    "source_rewrite_enum_classes.rb" => %w[enum-maker-check],
    "source_rewrite_enum_each.rb" => %w[generator-check],
    "source_rewrite_enum_for.rb" => %w[block-stop-check generator-check splat-super-check thread-file-stop-check],
    "source_rewrite_enum_methods.rb" => %w[block-shape-check],
    "source_rewrite_env.rb" => %w[env-check],
    "source_rewrite_errno.rb" => %w[block-stop-check definition-rest-check file-check socket-check thread-file-stop-check],
    "source_rewrite_error_fields.rb" => %w[argument-rest-check error-fields-check misfit-call-check],
    "source_rewrite_error_inits.rb" => %w[core-reopen-check],
    "source_rewrite_error_makers.rb" => %w[class-stop-check core-inheritance-check],
    "source_rewrite_error_shown.rb" => %w[core-inheritance-check],
    "source_rewrite_errors.rb" => %w[core-inheritance-check implicit-method-check splat-super-check],
    "source_rewrite_eval_bodies.rb" => %w[block-shape-check class-stop-check core-stop-check eval-body-check],
    "source_rewrite_exit.rb" => %w[exit-check],
    "source_rewrite_exit_hooks.rb" => %w[fixed-code-check],
    "source_rewrite_fiber_control.rb" => %w[block-stop-check fiber-check],
    "source_rewrite_fiber_inline.rb" => %w[fiber-check],
    "source_rewrite_fibers.rb" => %w[block-stop-check fiber-check thread-file-stop-check],
    "source_rewrite_files.rb" => %w[argument-rest-check block-stop-check directory-check file-check file-form-check file-stat-check io-buffer-check socket-check thread-file-stop-check],
    "source_rewrite_fill.rb" => %w[fill-check],
    "source_rewrite_fixed_code.rb" => %w[fixed-code-check],
    "source_rewrite_for.rb" => %w[generator-check],
    "source_rewrite_format.rb" => %w[format-directives-check],
    "source_rewrite_forms.rb" => %w[array-hash-rest-check constant-block-check definition-check definition-rest-check helper-check object-identity-check self-redefine-check short-form-check],
    "source_rewrite_functions.rb" => %w[format-directives-check marshal-object-check pack-check],
    "source_rewrite_generators.rb" => %w[block-stop-check generator-check],
    "source_rewrite_global_alias.rb" => %w[definition-check],
    "source_rewrite_handed_blocks.rb" => %w[block-form-check block-stop-check],
    "source_rewrite_hidden_class.rb" => %w[builtin-block-check class-stop-check definition-check object-key-check],
    "source_rewrite_hidden_self.rb" => %w[rewrite-mix-check],
    "source_rewrite_hook_bodies.rb" => %w[class-stop-check eval-body-check hook-body-check],
    "source_rewrite_identity_hash.rb" => %w[value-ops-check],
    "source_rewrite_implicit.rb" => %w[core-base-check core-class-check core-reopen-check core-stop-check implicit-method-check stop-condition-check],
    "source_rewrite_init_returns.rb" => %w[short-form-check],
    "source_rewrite_inject.rb" => %w[enum-name-check],
    "source_rewrite_input.rb" => %w[input-check],
    "source_rewrite_input_pieces.rb" => %w[input-check],
    "source_rewrite_interpreter_globals.rb" => %w[short-form-check],
    "source_rewrite_io_buffer.rb" => %w[block-stop-check io-buffer-check thread-file-stop-check],
    "source_rewrite_ivar_lists.rb" => %w[mark-stop-check marshal-object-check reflection-call-check small-forms-check struct-base-check],
    "source_rewrite_keyword_box.rb" => %w[argument-form-check block-stop-check keyword-box-check keyword-form-check mark-stop-check misfit-call-check],
    "source_rewrite_keyword_calls.rb" => %w[block-shape-check keyword-call-check mark-stop-check],
    "source_rewrite_kinds.rb" => %w[reflection-call-check],
    "source_rewrite_lacks.rb" => %w[generator-check implicit-method-check keyword-form-check mark-stop-check misfit-call-check own-operator-check],
    "source_rewrite_lacks_bare.rb" => %w[bare-call-check core-base-check error-fields-check],
    "source_rewrite_last_match.rb" => %w[last-match-check],
    "source_rewrite_lazy.rb" => %w[enum-maker-check small-forms-check],
    "source_rewrite_libraries.rb" => %w[builtin-keyword-check library-check stream-check],
    "source_rewrite_list_changes.rb" => %w[core-stop-check method-table-check reflection-call-check stop-condition-check],
    "source_rewrite_list_values.rb" => %w[method-table-check reflection-call-check],
    "source_rewrite_lists.rb" => %w[core-stop-check method-table-check reflection-call-check stop-condition-check],
    "source_rewrite_literal_forms.rb" => %w[class-statement-check],
    "source_rewrite_literal_sends.rb" => %w[core-inheritance-check core-reopen-check],
    "source_rewrite_made_names.rb" => %w[block-passing-check runtime-send-check],
    "source_rewrite_main_ivars.rb" => %w[bare-call-check],
    "source_rewrite_main_methods.rb" => %w[definition-rest-check],
    "source_rewrite_main_self.rb" => %w[class-stop-check definition-check],
    "source_rewrite_many_procs.rb" => %w[block-shape-check proc-check],
    "source_rewrite_marshal.rb" => %w[marshal-object-check],
    "source_rewrite_method_keywords.rb" => %w[eval-body-check method-value-check],
    "source_rewrite_method_table.rb" => %w[class-body-check class-stop-check definition-check definition-rest-check method-table-check],
    "source_rewrite_methods.rb" => %w[block-passing-check method-value-check thread-check],
    "source_rewrite_missing.rb" => %w[argument-rest-check implicit-method-check implicit-name-check method-table-check stop-condition-check],
    "source_rewrite_missing_constants.rb" => %w[class-body-check class-form-check namespace-check],
    "source_rewrite_missing_flow.rb" => %w[method-table-check],
    "source_rewrite_mixed_objects.rb" => %w[short-form-check],
    "source_rewrite_mixin_defaults.rb" => %w[block-stop-check class-body-check],
    "source_rewrite_mixin_forms.rb" => %w[block-stop-check class-form-check],
    "source_rewrite_mixin_inspect.rb" => %w[block-stop-check implicit-method-check],
    "source_rewrite_module_values.rb" => %w[class-stop-check core-call-check hook-body-check module-value-check],
    "source_rewrite_modules.rb" => %w[block-shape-check body-check class-stop-check definition-rest-check hook-body-check mark-stop-check own-operator-check],
    "source_rewrite_name_texts.rb" => %w[class-stop-check],
    "source_rewrite_namesakes.rb" => %w[namespace-check splat-check],
    "source_rewrite_namespace_missing.rb" => %w[constant-lookup-check namespace-check],
    "source_rewrite_namespaces.rb" => %w[class-form-check constant-lookup-check definition-check file-check hook-body-check namespace-check socket-check thread-file-stop-check],
    "source_rewrite_native_super.rb" => %w[implicit-name-check],
    "source_rewrite_number_convert.rb" => %w[builtin-keyword-check fill-check number-convert-check],
    "source_rewrite_object_ids.rb" => %w[reflection-call-check small-forms-check],
    "source_rewrite_operators.rb" => %w[body-check core-stop-check definition-check implicit-method-check object-key-check own-name-check own-operator-check stop-condition-check],
    "source_rewrite_own_exec.rb" => %w[instance-exec-check runtime-send-check],
    "source_rewrite_own_freeze.rb" => %w[argument-rest-check copy-check own-name-check],
    "source_rewrite_own_names.rb" => %w[own-name-check splat-super-check],
    "source_rewrite_own_new.rb" => %w[class-stop-check core-inheritance-check definition-check late-call-check own-new-check],
    "source_rewrite_pack.rb" => %w[block-shape-check mark-stop-check pack-check],
    "source_rewrite_packed_procs.rb" => %w[argument-form-check block-passing-check block-shape-check eval-body-check keyword-form-check runtime-send-check],
    "source_rewrite_parameter_shapes.rb" => %w[block-shape-check],
    "source_rewrite_params.rb" => %w[proc-check],
    "source_rewrite_plain_forms.rb" => %w[argument-form-check argument-rest-check block-shape-check class-stop-check core-stop-check definition-check plain-form-check],
    "source_rewrite_proc_jumps.rb" => %w[block-passing-check late-call-check],
    "source_rewrite_proc_same.rb" => %w[copy-check self-redefine-check],
    "source_rewrite_proc_values.rb" => %w[block-value-check instance-exec-check],
    "source_rewrite_process.rb" => %w[clock-value-check],
    "source_rewrite_procs.rb" => %w[argument-form-check block-form-check block-shape-check block-stop-check block-value-check implicit-method-check proc-check],
    "source_rewrite_raise_forms.rb" => %w[block-shape-check],
    "source_rewrite_raised_values.rb" => %w[module-value-check],
    "source_rewrite_random.rb" => %w[random-use-check random-value-check],
    "source_rewrite_random_draws.rb" => %w[random-value-check],
    "source_rewrite_range_new.rb" => %w[core-reopen-check],
    "source_rewrite_range_values.rb" => %w[object-key-check range-value-check],
    "source_rewrite_range_walk.rb" => %w[block-stop-check core-reopen-check],
    "source_rewrite_record_aliases.rb" => %w[definition-rest-check],
    "source_rewrite_record_class.rb" => %w[definition-check],
    "source_rewrite_record_keywords.rb" => %w[mark-stop-check],
    "source_rewrite_record_members.rb" => %w[anonymous-record-check],
    "source_rewrite_redo.rb" => %w[short-form-check small-forms-check],
    "source_rewrite_reflection.rb" => %w[mark-stop-check misfit-call-check reflection-call-check reflection-check struct-base-check],
    "source_rewrite_regexp.rb" => %w[last-match-check regexp-check],
    "source_rewrite_requires.rb" => %w[library-check],
    "source_rewrite_rescue_values.rb" => %w[core-inheritance-check],
    "source_rewrite_respond.rb" => %w[implicit-method-check reflection-call-check respond-check],
    "source_rewrite_ruby_constants.rb" => %w[core-call-check],
    "source_rewrite_same_forms.rb" => %w[definition-rest-check fixed-code-check],
    "source_rewrite_self_calls.rb" => %w[block-shape-check late-call-check],
    "source_rewrite_self_receivers.rb" => %w[stop-condition-check],
    "source_rewrite_self_redefine.rb" => %w[define-method-check self-redefine-check],
    "source_rewrite_send.rb" => %w[block-passing-check core-reopen-check enum-name-check mark-stop-check runtime-send-check],
    "source_rewrite_send_names.rb" => %w[core-reopen-check enum-name-check runtime-send-check],
    "source_rewrite_short_forms.rb" => %w[short-form-check],
    "source_rewrite_shown_forms.rb" => %w[block-shape-check namespace-check rewrite-mix-check],
    "source_rewrite_slices.rb" => %w[block-shape-check builtin-block-check],
    "source_rewrite_small_calls.rb" => %w[core-class-check implicit-method-check regexp-syntax-check small-forms-check],
    "source_rewrite_sockets.rb" => %w[socket-check thread-file-stop-check],
    "source_rewrite_splat.rb" => %w[block-delivery-check definition-check misfit-call-check splat-check splat-super-check],
    "source_rewrite_splat_forms.rb" => %w[splat-super-check],
    "source_rewrite_streams.rb" => %w[file-form-check stream-check],
    "source_rewrite_strings.rb" => %w[misfit-call-check string-form-check],
    "source_rewrite_struct_bases.rb" => %w[class-stop-check keyword-form-check struct-base-check],
    "source_rewrite_struct_keywords.rb" => %w[argument-rest-check builtin-keyword-check keyword-form-check],
    "source_rewrite_super.rb" => %w[block-stop-check definition-rest-check keyword-form-check object-key-check super-check],
    "source_rewrite_sync.rb" => %w[sync-check thread-file-stop-check],
    "source_rewrite_thread_effects.rb" => %w[block-stop-check sync-check thread-check],
    "source_rewrite_thread_queues.rb" => %w[block-stop-check sync-check thread-check],
    "source_rewrite_thread_shared.rb" => %w[block-stop-check sync-check thread-check],
    "source_rewrite_threads.rb" => %w[block-stop-check sync-check thread-check thread-file-stop-check],
    "source_rewrite_time.rb" => %w[clock-value-check stop-condition-check time-value-check],
    "source_rewrite_time_classes.rb" => %w[time-class-check],
    "source_rewrite_to_ary.rb" => %w[argument-rest-check core-base-check implicit-method-check own-name-check short-form-check stop-condition-check],
    "source_rewrite_to_proc.rb" => %w[core-stop-check implicit-method-check],
    "source_rewrite_top_names.rb" => %w[definition-check definition-rest-check hook-body-check short-form-check],
    "source_rewrite_unblocked.rb" => %w[block-shape-check proc-check],
    "source_rewrite_uncalled.rb" => %w[core-stop-check stop-condition-check],
    "source_rewrite_unfrozen_literals.rb" => %w[],
    "source_rewrite_unused_blocks.rb" => %w[array-hash-rest-check builtin-block-check],
    "source_rewrite_value_constants.rb" => %w[block-stop-check class-body-check class-stop-check constant-lookup-check namespace-check],
    "source_rewrite_value_ivars.rb" => %w[mark-stop-check struct-base-check],
    "source_rewrite_value_ops.rb" => %w[own-operator-check value-ops-check],
    "source_rewrite_values.rb" => %w[error-fields-check respond-check small-forms-check],
    "source_rewrite_visibility.rb" => %w[class-stop-check definition-rest-check hook-body-check stop-condition-check thread-file-stop-check visibility-check],
    "string_encoding.rb" => %w[object-identity-check string-encoding-check],
    "string_flow.rb" => %w[object-identity-check str-sym-check string-identity-check],
    "world_outside.rb" => %w[world-check],
    "world_prelude/data.rb" => %w[world-check],
    "world_prelude/enumerable.rb" => %w[world-check],
    "world_prelude/env.rb" => %w[world-check],
    "world_prelude/forwardable.rb" => %w[world-check],
    "world_prelude/struct.rb" => %w[world-check],
    "world_reader.rb" => %w[world-check]
  }.freeze
  READER = %r{\Aharness/(?:ast|ast_(?!threads_check)\w+|source_rewrite(?!_check|_input_prelude)\w*|class_world|core_methods|exception_identity|exception_names|fresh_strings|nested_eq|repeated_procs|required_files|string_encoding|string_flow|world_outside|world_reader|library_sources/\w+|world_prelude/\w+)\.rb\z}
  # どの検査にも響く入口。変えただけでは選ばない（changed-programs がいつも見る）
  ENTRIES = %w[harness/ast.rb harness/core_methods.rb harness/source_rewrite.rb].freeze

  attr_reader :chosen

  # changed は変わったファイル、makefile_diff は Makefile の変わった行
  def initialize(changed, makefile_diff: "", root: ROOT)
    @root = root
    @makefile = read("Makefile")
    @groups = GROUPS.keys.to_h { |g| [g, @makefile.scan(/^#{g}: (\S+)$/).flatten] }
    @chosen = {}
    choose(@groups["check-static"] + ALWAYS, "いつも流す")
    makefile_diff.scan(/^[+-](?!\+\+|--).*$/).each { |l| choose(l.scan(/[\w-]+-check\b/) + scripts_checks(l.scan(%r{harness/\w+\.rb})), "Makefile") }
    changed.each { choose(checks_for(_1), _1) }
  end

  def names(kind) = @chosen.keys.select { kind_of_check(_1) == kind }.sort

  private

  def read(rel) = File.read(File.join(@root, rel), encoding: "UTF-8")
  def all = @groups.values.flatten
  def kind_of_check(name) = name == "changed-programs" ? :serial : GROUPS[@groups.find { |_, v| v.include?(name) }&.first]

  def choose(names, why)
    names.each { |n| @chosen[n] ||= why if n == "changed-programs" || all.include?(n) }
  end

  def checks_for(file)
    return all if PINS.include?(file)
    return semantics.include?(file) ? @groups["check-diff"] + @groups["check-multi"] : [] if file.end_with?(".lean")
    return CLI if file.start_with?("bin/") || file == "spinelean.gemspec"
    return [] unless file.start_with?("harness/")

    return [] if ENTRIES.include?(file)

    direct = scripts_checks([file])
    return direct unless file.match?(READER)

    direct | READER_CHECKS.fetch(file.delete_prefix("harness/")) { READER_CHECKS.values.flatten.uniq }
  end

  # files のどれかを使う検査
  def scripts_checks(files) = files.empty? ? [] : uses.filter_map { |name, used| name if files.any? { used.include?(_1) } }

  # 検査の名前と、その検査が動かす harness/ のファイル（読む側のファイルの先はたどらない）
  def uses
    @uses ||= all.to_h do |name|
      recipe = @makefile[/^#{Regexp.escape(name)}:.*\n((?:\t.*\n)*)/, 1].to_s
      [name, closure(recipe.scan(%r{harness/\w+\.rb}).uniq) { |f| f.match?(READER) ? [] : read(f).scan(/^\s*require_relative "([\w\/]+)"/).flatten.map { |r| "harness/#{r}.rb" } }]
    end
  end

  # 意味論を動かす実行ファイルに入る Lean のファイル
  def semantics
    @semantics ||= closure(["lean/SpinelRunOnly.lean"]) { |f| read(f).scan(/^import (Spinel[\w.]+)/).flatten.map { |m| "lean/#{m.tr(".", "/")}.lean" } } + ["lean/SpinelRun.lean"]
  end

  def closure(files)
    seen = []
    until files.empty?
      f = files.shift
      next if seen.include?(f) || !File.file?(File.join(@root, f))

      seen << f
      files += yield(f)
    end
    seen
  end

  class << self
    def git(*args)
      out, err, st = Open3.capture3("git", "-c", "core.quotePath=false", *args, chdir: ROOT)
      abort "pr-checks: git #{args.join(" ")} が失敗した\n#{err}" unless st.success?
      out
    end

    def current
      base = git("merge-base", "origin/main", "HEAD").strip
      changed = git("diff", "--name-only", "--no-renames", base).lines(chomp: true) + git("ls-files", "--others", "--exclude-standard").lines(chomp: true)
      new(changed, makefile_diff: git("diff", "-U0", base, "--", "Makefile"))
    end
  end
end

if $PROGRAM_NAME == __FILE__
  checks = PrChecks.current
  case ARGV
  in [] then checks.chosen.sort.each { |name, why| puts "#{name}: #{why}" }
  in ["parallel" | "serial" => kind] then puts checks.names(kind.to_sym)
  end
end
