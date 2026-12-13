-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/rubyos_rubyfs.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.RubyosRubyfs

open SpinelSem

/-- `class AtaDisk` -/
def «AtaDisk» : ClassDef where
  name := "AtaDisk"
  members := []

/-- `class MemoryDisk` の `def initialize(sectors)` -/
def MemoryDisk.«initialize» : MethodDef where
  name := "initialize"
  params := ["sectors"]
  body := (.seq (.ivarSet "@sectors" (.var "sectors")) (.ivarSet "@data" (.hash [.nil])))

/-- `class MemoryDisk` の `def present?()` -/
def MemoryDisk.«present?» : MethodDef where
  name := "present?"
  params := []
  body := (.bool true)

/-- `class MemoryDisk` の `def failed?()` -/
def MemoryDisk.«failed?» : MethodDef where
  name := "failed?"
  params := []
  body := (.bool false)

/-- `class MemoryDisk` の `def sectors()` -/
def MemoryDisk.«sectors» : MethodDef where
  name := "sectors"
  params := []
  body := (.ivar "@sectors")

/-- `class MemoryDisk` の `def flush()` -/
def MemoryDisk.«flush» : MethodDef where
  name := "flush"
  params := []
  body := .nil

/-- `class MemoryDisk` の `def read(lba, count, into, offset)` -/
def MemoryDisk.«read» : MethodDef where
  name := "read"
  params := ["lba", "count", "into", "offset"]
  body := (.sendBlock (.var "count") "times" [] ["s"] ["s", "sector", "base"] (.seq (.assign "sector" (.send (.ivar "@data") "[]" [(.binop .add (.var "lba") (.var "s"))])) (.seq (.assign "base" (.binop .add (.var "offset") (.binop .mul (.var "s") (.int 512)))) (.sendBlock (.int 512) "times" [] ["i"] ["i"] (.send (.var "into") "[]=" [(.binop .add (.var "base") (.var "i")), (.ite (.var "sector") (.send (.var "sector") "[]" [(.var "i")]) (.int 0))])))))

/-- `class MemoryDisk` の `def write(lba, count, from, offset)` -/
def MemoryDisk.«write» : MethodDef where
  name := "write"
  params := ["lba", "count", "from", "offset"]
  body := (.sendBlock (.var "count") "times" [] ["s"] ["s"] (.send (.ivar "@data") "[]=" [(.binop .add (.var "lba") (.var "s")), (.send (.var "from") "[]" [(.binop .add (.var "offset") (.binop .mul (.var "s") (.int 512))), (.int 512)])]))

/-- `class MemoryDisk` -/
def «MemoryDisk» : ClassDef where
  name := "MemoryDisk"
  members := [.defn MemoryDisk.«initialize», .defn MemoryDisk.«present?», .defn MemoryDisk.«failed?», .defn MemoryDisk.«sectors», .defn MemoryDisk.«flush», .defn MemoryDisk.«read», .defn MemoryDisk.«write»]

/-- `class RubyFS` の `def initialize(disk)` -/
def RubyFS.«initialize» : MethodDef where
  name := "initialize"
  params := ["disk"]
  body := (.seq (.ivarSet "@disk" (.var "disk")) (.seq (.ivarSet "@state" (.const "RubyFS::NO_DISK")) (.seq (.ivarSet "@formatted_now" (.bool false)) (.seq (.ivarSet "@block" (.binop .mul (.arr [(.int 0)]) (.const "RubyFS::BLOCK_BYTES"))) (.seq (.ivarSet "@sector" (.binop .mul (.arr [(.int 0)]) (.const "AtaDisk::SECTOR_BYTES"))) (.seq (.ivarSet "@saving" (.bool false)) (.seq (.ivarSet "@save_name" (.str "")) (.seq (.ivarSet "@save_text" (.str "")) (.seq (.ivarSet "@save_blocks" (.arr [(.int 0)])) (.seq (.ivarSet "@save_index" (.int 0)) (.seq (.send .self "plan_layout" [(.int 0)]) (.send .self "reset_contents" []))))))))))))

/-- `class RubyFS` の `def state()` -/
def RubyFS.«state» : MethodDef where
  name := "state"
  params := []
  body := (.ite (.send (.ivar "@disk") "failed?" []) (.const "RubyFS::FAILED") (.ivar "@state"))

/-- `class RubyFS` の `def ready?()` -/
def RubyFS.«ready?» : MethodDef where
  name := "ready?"
  params := []
  body := (.binop .eq (.send .self "state" []) (.const "RubyFS::READY"))

/-- `class RubyFS` の `def formatted_now?()` -/
def RubyFS.«formatted_now?» : MethodDef where
  name := "formatted_now?"
  params := []
  body := (.ivar "@formatted_now")

/-- `class RubyFS` の `def free_bytes()` -/
def RubyFS.«free_bytes» : MethodDef where
  name := "free_bytes"
  params := []
  body := (.binop .mul (.ivar "@free_blocks") (.const "RubyFS::BLOCK_BYTES"))

/-- `class RubyFS` の `def capacity_bytes()` -/
def RubyFS.«capacity_bytes» : MethodDef where
  name := "capacity_bytes"
  params := []
  body := (.binop .mul (.send (.arr [(.binop .sub (.ivar "@total_blocks") (.ivar "@data_start")), (.int 0)]) "max" []) (.const "RubyFS::BLOCK_BYTES"))

/-- `class RubyFS` の `def mount()` -/
def RubyFS.«mount» : MethodDef where
  name := "mount"
  params := []
  body := (.seq (.ivarSet "@state" (.send .self "mounted_state" [])) (.send .self "state" []))

/-- `class RubyFS` の `def format()` -/
def RubyFS.«format» : MethodDef where
  name := "format"
  params := []
  body := (.seq (.ite (.send (.ivar "@disk") "present?" []) .nil (.ret .nil)) (.seq (.send .self "plan_layout" [(.send .self "blocks_on_disk" [])]) (.seq (.ite (.send .self "large_enough?" []) .nil (.ret .nil)) (.seq (.ivarSet "@saving" (.bool false)) (.seq (.ivarSet "@save_text" (.str "")) (.seq (.send .self "write_empty_volume" []) (.ivarSet "@state" (.const "RubyFS::READY"))))))))

/-- `class RubyFS` の `def name_at(slot)` -/
def RubyFS.«name_at» : MethodDef where
  name := "name_at"
  params := ["slot"]
  body := (.send (.ivar "@names") "[]" [(.var "slot")])

/-- `class RubyFS` の `def read_file(slot)` -/
def RubyFS.«read_file» : MethodDef where
  name := "read_file"
  params := ["slot"]
  body := (.seq (.assign "size" (.send (.ivar "@sizes") "[]" [(.var "slot")])) (.seq (.assign "text" (.send (.binop .mul (.str "\x00") (.var "size")) "%str_new" [])) (.seq (.assign "block" (.send (.ivar "@firsts") "[]" [(.var "slot")])) (.seq (.assign "offset" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "offset") (.var "size")) (.seq (.send .self "read_block" [(.var "block")]) (.seq (.send .self "copy_to_text" [(.var "text"), (.var "offset"), (.send (.arr [(.binop .sub (.var "size") (.var "offset")), (.const "RubyFS::BLOCK_BYTES")]) "min" [])]) (.seq (.assign "offset" (.binop .add (.var "offset") (.const "RubyFS::BLOCK_BYTES"))) (.assign "block" (.send (.ivar "@table") "[]" [(.var "block")])))))) (.var "text"))))))

/-- `class RubyFS` の `def intact?(slot, text)` -/
def RubyFS.«intact?» : MethodDef where
  name := "intact?"
  params := ["slot", "text"]
  body := (.binop .eq (.call "RubyFS.checksum" [(.var "text")]) (.send (.ivar "@checksums") "[]" [(.var "slot")]))

/-- `class RubyFS` の `def begin_save(name, text)` -/
def RubyFS.«begin_save» : MethodDef where
  name := "begin_save"
  params := ["name", "text"]
  body := (.seq (.ite (.orOp (.orOp (.send (.var "name") "empty?" []) (.binop .gt (.send (.var "name") "bytesize" []) (.const "RubyFS::NAME_BYTES"))) (.send (.var "name") "include?" [(.str "\x00")])) (.ret (.const "RubyFS::BAD_NAME")) .nil) (.seq (.assign "slot" (.send .self "slot_of" [(.var "name")])) (.seq (.ite (.andOp (.binop .lt (.var "slot") (.int 0)) (.binop .lt (.send .self "slot_of" [(.str "")]) (.int 0))) (.ret (.const "RubyFS::DIRECTORY_FULL")) .nil) (.seq (.assign "needed" (.call "RubyFS.blocks_for" [(.send (.var "text") "bytesize" [])])) (.seq (.ite (.binop .gt (.var "needed") (.ivar "@free_blocks")) (.seq (.ite (.orOp (.binop .lt (.var "slot") (.int 0)) (.binop .gt (.var "needed") (.binop .add (.ivar "@free_blocks") (.call "RubyFS.blocks_for" [(.send (.ivar "@sizes") "[]" [(.var "slot")])])))) (.ret (.const "RubyFS::NO_SPACE")) .nil) (.send .self "remove" [(.var "name")])) .nil) (.seq (.ivarSet "@save_name" (.var "name")) (.seq (.ivarSet "@save_text" (.var "text")) (.seq (.ivarSet "@save_blocks" (.send .self "allocate" [(.var "needed")])) (.seq (.ivarSet "@save_index" (.int 0)) (.seq (.ivarSet "@saving" (.bool true)) (.const "RubyFS::STARTED")))))))))))

/-- `class RubyFS` の `def saving?()` -/
def RubyFS.«saving?» : MethodDef where
  name := "saving?"
  params := []
  body := (.andOp (.ivar "@saving") (.send .self "ready?" []))

/-- `class RubyFS` の `def save_step()` -/
def RubyFS.«save_step» : MethodDef where
  name := "save_step"
  params := []
  body := (.seq (.ite (.send .self "saving?" []) .nil (.ret .nil)) (.seq (.ite (.binop .eq (.ivar "@save_index") (.send (.ivar "@save_blocks") "size" [])) (.ret (.send .self "enter_in_directory" [])) .nil) (.seq (.send .self "copy_from_text" [(.ivar "@save_text"), (.binop .mul (.ivar "@save_index") (.const "RubyFS::BLOCK_BYTES"))]) (.seq (.send .self "write_block" [(.send (.ivar "@save_blocks") "[]" [(.ivar "@save_index")])]) (.ivarSet "@save_index" (.binop .add (.ivar "@save_index") (.int 1)))))))

/-- `class RubyFS` の `def remove(name)` -/
def RubyFS.«remove» : MethodDef where
  name := "remove"
  params := ["name"]
  body := (.seq (.assign "slot" (.send .self "slot_of" [(.var "name")])) (.seq (.ite (.binop .lt (.var "slot") (.int 0)) (.ret .nil) .nil) (.seq (.assign "first" (.send (.ivar "@firsts") "[]" [(.var "slot")])) (.seq (.assign "blocks" (.call "RubyFS.blocks_for" [(.send (.ivar "@sizes") "[]" [(.var "slot")])])) (.seq (.send .self "set_entry" [(.var "slot"), (.str ""), (.int 0), (.int 0), (.int 0)]) (.seq (.send .self "write_directory_sector" [(.var "slot")]) (.seq (.send .self "release" [(.var "first"), (.var "blocks")]) (.send .self "write_dirty_table" []))))))))

/-- `class RubyFS` の `def flush()` -/
def RubyFS.«flush» : MethodDef where
  name := "flush"
  params := []
  body := (.send (.ivar "@disk") "flush" [])

/-- `class RubyFS` の `def blocks_on_disk()` -/
def RubyFS.«blocks_on_disk» : MethodDef where
  name := "blocks_on_disk"
  params := []
  body := (.binop .div (.send (.ivar "@disk") "sectors" []) (.const "RubyFS::SECTORS_PER_BLOCK"))

/-- `class RubyFS` の `def plan_layout(blocks)` -/
def RubyFS.«plan_layout» : MethodDef where
  name := "plan_layout"
  params := ["blocks"]
  body := (.seq (.ivarSet "@total_blocks" (.send (.arr [(.var "blocks"), (.const "RubyFS::MAX_BLOCKS")]) "min" [])) (.seq (.ivarSet "@table_blocks" (.call "RubyFS.blocks_for" [(.binop .mul (.ivar "@total_blocks") (.const "RubyFS::TABLE_ENTRY_BYTES"))])) (.ivarSet "@data_start" (.binop .add (.const "RubyFS::TABLE_START") (.ivar "@table_blocks")))))

/-- `class RubyFS` の `def large_enough?()` -/
def RubyFS.«large_enough?» : MethodDef where
  name := "large_enough?"
  params := []
  body := (.binop .ge (.ivar "@total_blocks") (.const "RubyFS::MIN_BLOCKS"))

/-- `class RubyFS` の `def reset_contents()` -/
def RubyFS.«reset_contents» : MethodDef where
  name := "reset_contents"
  params := []
  body := (.seq (.ivarSet "@names" (.binop .mul (.arr [(.str "")]) (.const "RubyFS::MAX_FILES"))) (.seq (.ivarSet "@sizes" (.binop .mul (.arr [(.int 0)]) (.const "RubyFS::MAX_FILES"))) (.seq (.ivarSet "@firsts" (.binop .mul (.arr [(.int 0)]) (.const "RubyFS::MAX_FILES"))) (.seq (.ivarSet "@checksums" (.binop .mul (.arr [(.int 0)]) (.const "RubyFS::MAX_FILES"))) (.seq (.ivarSet "@table" (.binop .mul (.arr [(.const "RubyFS::FREE")]) (.ivar "@total_blocks"))) (.seq (.ivarSet "@table_dirty" (.binop .mul (.arr [(.bool false)]) (.binop .mul (.ivar "@table_blocks") (.const "RubyFS::SECTORS_PER_BLOCK")))) (.seq (.ivarSet "@claimed" (.binop .mul (.arr [(.bool false)]) (.ivar "@total_blocks"))) (.seq (.ivarSet "@free_blocks" (.send (.arr [(.binop .sub (.ivar "@total_blocks") (.ivar "@data_start")), (.int 0)]) "max" [])) (.ivarSet "@next_search" (.ivar "@data_start"))))))))))

/-- `class RubyFS` の `def mounted_state()` -/
def RubyFS.«mounted_state» : MethodDef where
  name := "mounted_state"
  params := []
  body := (.seq (.ite (.send (.ivar "@disk") "present?" []) .nil (.ret (.const "RubyFS::NO_DISK"))) (.seq (.send .self "read_block" [(.int 0)]) (.seq (.ite (.send .self "magic?" []) (.ret (.send .self "load_volume" [])) .nil) (.seq (.send .self "plan_layout" [(.send .self "blocks_on_disk" [])]) (.seq (.ite (.andOp (.send .self "large_enough?" []) (.send .self "blank?" [])) .nil (.ret (.const "RubyFS::FOREIGN"))) (.seq (.send .self "write_empty_volume" []) (.seq (.ivarSet "@formatted_now" (.bool true)) (.const "RubyFS::READY"))))))))

/-- `class RubyFS` の `def magic?()` -/
def RubyFS.«magic?» : MethodDef where
  name := "magic?"
  params := []
  body := (.seq (.sendBlock (.send (.const "RubyFS::MAGIC") "bytesize" []) "times" [] ["index"] ["index"] (.ite (.binop .ne (.send (.ivar "@block") "[]" [(.var "index")]) (.send (.const "RubyFS::MAGIC") "getbyte" [(.var "index")])) (.ret (.bool false)) .nil)) (.bool true))

/-- `class RubyFS` の `def blank?()` -/
def RubyFS.«blank?» : MethodDef where
  name := "blank?"
  params := []
  body := (.seq (.sendBlock (.const "RubyFS::BLANK_CHECK_BLOCKS") "times" [] ["block"] ["block"] (.seq (.send .self "read_block" [(.var "block")]) (.ite (.orOp (.send (.ivar "@disk") "failed?" []) (.sendBlock (.ivar "@block") "any?" [] ["byte"] ["byte"] (.binop .ne (.var "byte") (.int 0)))) (.ret (.bool false)) .nil))) (.bool true))

/-- `class RubyFS` の `def load_volume()` -/
def RubyFS.«load_volume» : MethodDef where
  name := "load_volume"
  params := []
  body := (.seq (.ite (.send .self "superblock_valid?" []) .nil (.ret (.const "RubyFS::DAMAGED"))) (.seq (.send .self "reset_contents" []) (.seq (.send .self "load_directory" []) (.seq (.send .self "load_table" []) (.seq (.ite (.send (.ivar "@disk") "failed?" []) (.ret (.const "RubyFS::FAILED")) .nil) (.seq (.ite (.andOp (.send .self "names_unique?" []) (.send .self "chains_valid?" [])) .nil (.ret (.const "RubyFS::DAMAGED"))) (.seq (.send .self "free_unclaimed_blocks" []) (.const "RubyFS::READY"))))))))

/-- `class RubyFS` の `def superblock_valid?()` -/
def RubyFS.«superblock_valid?» : MethodDef where
  name := "superblock_valid?"
  params := []
  body := (.seq (.ite (.binop .ne (.send .self "get32" [(.ivar "@block"), (.const "RubyFS::SUPERBLOCK_CHECKSUM_AT")]) (.send .self "block_checksum" [(.const "RubyFS::SUPERBLOCK_CHECKSUM_AT")])) (.ret (.bool false)) .nil) (.seq (.assign "total" (.send .self "get32" [(.ivar "@block"), (.const "RubyFS::TOTAL_BLOCKS_AT")])) (.seq (.ite (.orOp (.binop .gt (.var "total") (.send .self "blocks_on_disk" [])) (.binop .gt (.var "total") (.const "RubyFS::MAX_BLOCKS"))) (.ret (.bool false)) .nil) (.seq (.send .self "plan_layout" [(.var "total")]) (.andOp (.andOp (.andOp (.andOp (.andOp (.andOp (.andOp (.send .self "large_enough?" []) (.binop .eq (.send .self "get32" [(.ivar "@block"), (.const "RubyFS::VERSION_AT")]) (.const "RubyFS::VERSION"))) (.binop .eq (.send .self "get32" [(.ivar "@block"), (.const "RubyFS::BLOCK_BYTES_AT")]) (.const "RubyFS::BLOCK_BYTES"))) (.binop .eq (.send .self "get32" [(.ivar "@block"), (.const "RubyFS::DIRECTORY_START_AT")]) (.const "RubyFS::DIRECTORY_START"))) (.binop .eq (.send .self "get32" [(.ivar "@block"), (.const "RubyFS::DIRECTORY_BLOCKS_AT")]) (.const "RubyFS::DIRECTORY_BLOCKS"))) (.binop .eq (.send .self "get32" [(.ivar "@block"), (.const "RubyFS::TABLE_START_AT")]) (.const "RubyFS::TABLE_START"))) (.binop .eq (.send .self "get32" [(.ivar "@block"), (.const "RubyFS::TABLE_BLOCKS_AT")]) (.ivar "@table_blocks"))) (.binop .eq (.send .self "get32" [(.ivar "@block"), (.const "RubyFS::DATA_START_AT")]) (.ivar "@data_start")))))))

/-- `class RubyFS` の `def load_directory()` -/
def RubyFS.«load_directory» : MethodDef where
  name := "load_directory"
  params := []
  body := (.sendBlock (.const "RubyFS::DIRECTORY_BLOCKS") "times" [] ["block"] ["block"] (.seq (.send .self "read_block" [(.binop .add (.const "RubyFS::DIRECTORY_START") (.var "block"))]) (.sendBlock (.const "RubyFS::ENTRIES_PER_BLOCK") "times" [] ["index"] ["index", "entry"] (.seq (.assign "entry" (.binop .mul (.var "index") (.const "RubyFS::ENTRY_BYTES"))) (.send .self "set_entry" [(.binop .add (.binop .mul (.var "block") (.const "RubyFS::ENTRIES_PER_BLOCK")) (.var "index")), (.send .self "name_in_block" [(.var "entry")]), (.send .self "get32" [(.ivar "@block"), (.binop .add (.var "entry") (.const "RubyFS::SIZE_AT"))]), (.send .self "get32" [(.ivar "@block"), (.binop .add (.var "entry") (.const "RubyFS::FIRST_BLOCK_AT"))]), (.send .self "get32" [(.ivar "@block"), (.binop .add (.var "entry") (.const "RubyFS::CHECKSUM_AT"))])])))))

/-- `class RubyFS` の `def name_in_block(offset)` -/
def RubyFS.«name_in_block» : MethodDef where
  name := "name_in_block"
  params := ["offset"]
  body := (.seq (.assign "length" (.int 0)) (.seq (.whileLoop (.andOp (.binop .lt (.var "length") (.const "RubyFS::NAME_BYTES")) (.binop .ne (.send (.ivar "@block") "[]" [(.binop .add (.var "offset") (.var "length"))]) (.int 0))) (.assign "length" (.binop .add (.var "length") (.int 1)))) (.seq (.assign "name" (.send (.binop .mul (.str "\x00") (.var "length")) "%str_new" [])) (.seq (.sendBlock (.var "length") "times" [] ["index"] ["index"] (.send (.var "name") "[]=" [(.var "index"), (.send (.send (.ivar "@block") "[]" [(.binop .add (.var "offset") (.var "index"))]) "%fresh" [(.str "chr")])])) (.var "name")))))

/-- `class RubyFS` の `def load_table()` -/
def RubyFS.«load_table» : MethodDef where
  name := "load_table"
  params := []
  body := (.sendBlock (.ivar "@table_blocks") "times" [] ["block"] ["block", "first", "count"] (.seq (.send .self "read_block" [(.binop .add (.const "RubyFS::TABLE_START") (.var "block"))]) (.seq (.assign "first" (.binop .mul (.var "block") (.const "RubyFS::TABLE_ENTRIES_PER_BLOCK"))) (.seq (.assign "count" (.send (.arr [(.const "RubyFS::TABLE_ENTRIES_PER_BLOCK"), (.binop .sub (.ivar "@total_blocks") (.var "first"))]) "min" [])) (.sendBlock (.var "count") "times" [] ["index"] ["index"] (.send (.ivar "@table") "[]=" [(.binop .add (.var "first") (.var "index")), (.send .self "get32" [(.ivar "@block"), (.binop .mul (.var "index") (.const "RubyFS::TABLE_ENTRY_BYTES"))])]))))))

/-- `class RubyFS` の `def names_unique?()` -/
def RubyFS.«names_unique?» : MethodDef where
  name := "names_unique?"
  params := []
  body := (.seq (.assign "used" (.sendBlock (.ite (.isA (.assign "%sym0" (.ivar "@names")) "Hash") (.send (.var "%sym0") "%sym_hash_two" []) (.var "%sym0")) "reject" [] ["__sym_x"] ["__sym_x"] (.send (.var "__sym_x") "empty?" []))) (.binop .eq (.send (.send (.var "used") "uniq" []) "size" []) (.send (.var "used") "size" [])))

/-- `class RubyFS` の `def chains_valid?()` -/
def RubyFS.«chains_valid?» : MethodDef where
  name := "chains_valid?"
  params := []
  body := (.seq (.sendBlock (.const "RubyFS::MAX_FILES") "times" [] ["slot"] ["slot"] (.seq (.ite (.send (.send (.ivar "@names") "[]" [(.var "slot")]) "empty?" []) (.next .nil) .nil) (.ite (.send .self "chain_valid?" [(.var "slot")]) .nil (.ret (.bool false))))) (.bool true))

/-- `class RubyFS` の `def chain_valid?(slot)` -/
def RubyFS.«chain_valid?» : MethodDef where
  name := "chain_valid?"
  params := ["slot"]
  body := (.seq (.assign "needed" (.call "RubyFS.blocks_for" [(.send (.ivar "@sizes") "[]" [(.var "slot")])])) (.seq (.assign "block" (.send (.ivar "@firsts") "[]" [(.var "slot")])) (.seq (.ite (.binop .eq (.var "needed") (.int 0)) (.ret (.binop .eq (.var "block") (.int 0))) .nil) (.seq (.sendBlock (.var "needed") "times" [] [] [] (.seq (.ite (.orOp (.orOp (.binop .lt (.var "block") (.ivar "@data_start")) (.binop .ge (.var "block") (.ivar "@total_blocks"))) (.send (.ivar "@claimed") "[]" [(.var "block")])) (.ret (.bool false)) .nil) (.seq (.send (.ivar "@claimed") "[]=" [(.var "block"), (.bool true)]) (.assign "block" (.send (.ivar "@table") "[]" [(.var "block")]))))) (.binop .eq (.var "block") (.const "RubyFS::END_OF_FILE"))))))

/-- `class RubyFS` の `def free_unclaimed_blocks()` -/
def RubyFS.«free_unclaimed_blocks» : MethodDef where
  name := "free_unclaimed_blocks"
  params := []
  body := (.seq (.ivarSet "@free_blocks" (.int 0)) (.seq (.assign "block" (.ivar "@data_start")) (.whileLoop (.binop .lt (.var "block") (.ivar "@total_blocks")) (.seq (.ite (.send (.ivar "@claimed") "[]" [(.var "block")]) .nil (.seq (.ite (.binop .ne (.send (.ivar "@table") "[]" [(.var "block")]) (.const "RubyFS::FREE")) (.send .self "mark_table" [(.var "block"), (.const "RubyFS::FREE")]) .nil) (.ivarSet "@free_blocks" (.binop .add (.ivar "@free_blocks") (.int 1))))) (.assign "block" (.binop .add (.var "block") (.int 1)))))))

/-- `class RubyFS` の `def write_empty_volume()` -/
def RubyFS.«write_empty_volume» : MethodDef where
  name := "write_empty_volume"
  params := []
  body := (.seq (.send .self "reset_contents" []) (.seq (.send (.ivar "@block") "fill" [(.int 0)]) (.seq (.sendBlock (.ivar "@data_start") "times" [] ["block"] ["block"] (.send .self "write_block" [(.var "block")])) (.seq (.sendBlock (.send (.const "RubyFS::MAGIC") "bytesize" []) "times" [] ["index"] ["index"] (.send (.ivar "@block") "[]=" [(.var "index"), (.send (.const "RubyFS::MAGIC") "getbyte" [(.var "index")])])) (.seq (.send .self "put32" [(.ivar "@block"), (.const "RubyFS::VERSION_AT"), (.const "RubyFS::VERSION")]) (.seq (.send .self "put32" [(.ivar "@block"), (.const "RubyFS::BLOCK_BYTES_AT"), (.const "RubyFS::BLOCK_BYTES")]) (.seq (.send .self "put32" [(.ivar "@block"), (.const "RubyFS::TOTAL_BLOCKS_AT"), (.ivar "@total_blocks")]) (.seq (.send .self "put32" [(.ivar "@block"), (.const "RubyFS::DIRECTORY_START_AT"), (.const "RubyFS::DIRECTORY_START")]) (.seq (.send .self "put32" [(.ivar "@block"), (.const "RubyFS::DIRECTORY_BLOCKS_AT"), (.const "RubyFS::DIRECTORY_BLOCKS")]) (.seq (.send .self "put32" [(.ivar "@block"), (.const "RubyFS::TABLE_START_AT"), (.const "RubyFS::TABLE_START")]) (.seq (.send .self "put32" [(.ivar "@block"), (.const "RubyFS::TABLE_BLOCKS_AT"), (.ivar "@table_blocks")]) (.seq (.send .self "put32" [(.ivar "@block"), (.const "RubyFS::DATA_START_AT"), (.ivar "@data_start")]) (.seq (.send .self "put32" [(.ivar "@block"), (.const "RubyFS::SUPERBLOCK_CHECKSUM_AT"), (.send .self "block_checksum" [(.const "RubyFS::SUPERBLOCK_CHECKSUM_AT")])]) (.seq (.send .self "write_block" [(.int 0)]) (.send (.ivar "@disk") "flush" [])))))))))))))))

/-- `class RubyFS` の `def enter_in_directory()` -/
def RubyFS.«enter_in_directory» : MethodDef where
  name := "enter_in_directory"
  params := []
  body := (.seq (.assign "slot" (.send .self "slot_of" [(.ivar "@save_name")])) (.seq (.ite (.binop .lt (.var "slot") (.int 0)) (.assign "slot" (.send .self "slot_of" [(.str "")])) .nil) (.seq (.assign "old_first" (.send (.ivar "@firsts") "[]" [(.var "slot")])) (.seq (.assign "old_blocks" (.ite (.send (.send (.ivar "@names") "[]" [(.var "slot")]) "empty?" []) (.int 0) (.call "RubyFS.blocks_for" [(.send (.ivar "@sizes") "[]" [(.var "slot")])]))) (.seq (.send .self "write_dirty_table" []) (.seq (.assign "first" (.ite (.send (.ivar "@save_blocks") "empty?" []) (.int 0) (.send (.ivar "@save_blocks") "[]" [(.int 0)]))) (.seq (.send .self "set_entry" [(.var "slot"), (.ivar "@save_name"), (.send (.ivar "@save_text") "bytesize" []), (.var "first"), (.call "RubyFS.checksum" [(.ivar "@save_text")])]) (.seq (.send .self "write_directory_sector" [(.var "slot")]) (.seq (.send .self "release" [(.var "old_first"), (.var "old_blocks")]) (.seq (.send .self "write_dirty_table" []) (.seq (.ivarSet "@save_text" (.str "")) (.ivarSet "@saving" (.bool false)))))))))))))

/-- `class RubyFS` の `def allocate(count)` -/
def RubyFS.«allocate» : MethodDef where
  name := "allocate"
  params := ["count"]
  body := (.seq (.assign "blocks" (.arr [])) (.seq (.assign "block" (.ivar "@next_search")) (.seq (.whileLoop (.binop .lt (.send (.var "blocks") "size" []) (.var "count")) (.seq (.ite (.binop .ge (.var "block") (.ivar "@total_blocks")) (.assign "block" (.ivar "@data_start")) .nil) (.seq (.ite (.binop .eq (.send (.ivar "@table") "[]" [(.var "block")]) (.const "RubyFS::FREE")) (.send (.var "blocks") "<<" [(.var "block")]) .nil) (.assign "block" (.binop .add (.var "block") (.int 1)))))) (.seq (.ivarSet "@next_search" (.var "block")) (.seq (.sendBlock (.var "blocks") "each_with_index" [] ["taken", "index"] ["taken", "index"] (.send .self "mark_table" [(.var "taken"), (.ite (.binop .lt (.binop .add (.var "index") (.int 1)) (.var "count")) (.send (.var "blocks") "[]" [(.binop .add (.var "index") (.int 1))]) (.const "RubyFS::END_OF_FILE"))])) (.seq (.ivarSet "@free_blocks" (.binop .sub (.ivar "@free_blocks") (.var "count"))) (.var "blocks")))))))

/-- `class RubyFS` の `def release(first, count)` -/
def RubyFS.«release» : MethodDef where
  name := "release"
  params := ["first", "count"]
  body := (.seq (.assign "block" (.var "first")) (.seq (.sendBlock (.var "count") "times" [] [] ["following"] (.seq (.assign "following" (.send (.ivar "@table") "[]" [(.var "block")])) (.seq (.send .self "mark_table" [(.var "block"), (.const "RubyFS::FREE")]) (.assign "block" (.var "following"))))) (.ivarSet "@free_blocks" (.binop .add (.ivar "@free_blocks") (.var "count")))))

/-- `class RubyFS` の `def slot_of(name)` -/
def RubyFS.«slot_of» : MethodDef where
  name := "slot_of"
  params := ["name"]
  body := (.seq (.sendBlock (.const "RubyFS::MAX_FILES") "times" [] ["slot"] ["slot"] (.ite (.binop .eq (.send (.ivar "@names") "[]" [(.var "slot")]) (.var "name")) (.ret (.var "slot")) .nil)) (.int (-1)))

/-- `class RubyFS` の `def set_entry(slot, name, size, first, checksum)` -/
def RubyFS.«set_entry» : MethodDef where
  name := "set_entry"
  params := ["slot", "name", "size", "first", "checksum"]
  body := (.seq (.send (.ivar "@names") "[]=" [(.var "slot"), (.var "name")]) (.seq (.send (.ivar "@sizes") "[]=" [(.var "slot"), (.var "size")]) (.seq (.send (.ivar "@firsts") "[]=" [(.var "slot"), (.var "first")]) (.send (.ivar "@checksums") "[]=" [(.var "slot"), (.var "checksum")]))))

/-- `class RubyFS` の `def write_directory_sector(slot)` -/
def RubyFS.«write_directory_sector» : MethodDef where
  name := "write_directory_sector"
  params := ["slot"]
  body := (.seq (.assign "first_slot" (.binop .sub (.var "slot") (.binop .mod (.var "slot") (.const "RubyFS::ENTRIES_PER_SECTOR")))) (.seq (.send (.ivar "@sector") "fill" [(.int 0)]) (.seq (.sendBlock (.const "RubyFS::ENTRIES_PER_SECTOR") "times" [] ["index"] ["index", "entry", "name"] (.seq (.assign "entry" (.binop .mul (.var "index") (.const "RubyFS::ENTRY_BYTES"))) (.seq (.assign "name" (.send (.ivar "@names") "[]" [(.binop .add (.var "first_slot") (.var "index"))])) (.seq (.sendBlock (.send (.var "name") "bytesize" []) "times" [] ["byte"] ["byte"] (.send (.ivar "@sector") "[]=" [(.binop .add (.var "entry") (.var "byte")), (.send (.var "name") "getbyte" [(.var "byte")])])) (.seq (.send .self "put32" [(.ivar "@sector"), (.binop .add (.var "entry") (.const "RubyFS::SIZE_AT")), (.send (.ivar "@sizes") "[]" [(.binop .add (.var "first_slot") (.var "index"))])]) (.seq (.send .self "put32" [(.ivar "@sector"), (.binop .add (.var "entry") (.const "RubyFS::FIRST_BLOCK_AT")), (.send (.ivar "@firsts") "[]" [(.binop .add (.var "first_slot") (.var "index"))])]) (.send .self "put32" [(.ivar "@sector"), (.binop .add (.var "entry") (.const "RubyFS::CHECKSUM_AT")), (.send (.ivar "@checksums") "[]" [(.binop .add (.var "first_slot") (.var "index"))])]))))))) (.send (.ivar "@disk") "write" [(.binop .add (.binop .mul (.const "RubyFS::DIRECTORY_START") (.const "RubyFS::SECTORS_PER_BLOCK")) (.binop .div (.var "slot") (.const "RubyFS::ENTRIES_PER_SECTOR"))), (.int 1), (.ivar "@sector"), (.int 0)]))))

/-- `class RubyFS` の `def mark_table(block, value)` -/
def RubyFS.«mark_table» : MethodDef where
  name := "mark_table"
  params := ["block", "value"]
  body := (.seq (.send (.ivar "@table") "[]=" [(.var "block"), (.var "value")]) (.send (.ivar "@table_dirty") "[]=" [(.binop .div (.var "block") (.const "RubyFS::TABLE_ENTRIES_PER_SECTOR")), (.bool true)]))

/-- `class RubyFS` の `def write_dirty_table()` -/
def RubyFS.«write_dirty_table» : MethodDef where
  name := "write_dirty_table"
  params := []
  body := (.sendBlock (.ivar "@table_dirty") "each_with_index" [] ["dirty", "sector"] ["dirty", "sector"] (.seq (.ite (.var "dirty") .nil (.next .nil)) (.seq (.send .self "write_table_sector" [(.var "sector")]) (.send (.ivar "@table_dirty") "[]=" [(.var "sector"), (.bool false)]))))

/-- `class RubyFS` の `def write_table_sector(sector)` -/
def RubyFS.«write_table_sector» : MethodDef where
  name := "write_table_sector"
  params := ["sector"]
  body := (.seq (.assign "first" (.binop .mul (.var "sector") (.const "RubyFS::TABLE_ENTRIES_PER_SECTOR"))) (.seq (.sendBlock (.const "RubyFS::TABLE_ENTRIES_PER_SECTOR") "times" [] ["index"] ["index", "block"] (.seq (.assign "block" (.binop .add (.var "first") (.var "index"))) (.send .self "put32" [(.ivar "@sector"), (.binop .mul (.var "index") (.const "RubyFS::TABLE_ENTRY_BYTES")), (.ite (.binop .lt (.var "block") (.ivar "@total_blocks")) (.send (.ivar "@table") "[]" [(.var "block")]) (.const "RubyFS::FREE"))]))) (.send (.ivar "@disk") "write" [(.binop .add (.binop .mul (.const "RubyFS::TABLE_START") (.const "RubyFS::SECTORS_PER_BLOCK")) (.var "sector")), (.int 1), (.ivar "@sector"), (.int 0)])))

/-- `class RubyFS` の `def read_block(block)` -/
def RubyFS.«read_block» : MethodDef where
  name := "read_block"
  params := ["block"]
  body := (.send (.ivar "@disk") "read" [(.binop .mul (.var "block") (.const "RubyFS::SECTORS_PER_BLOCK")), (.const "RubyFS::SECTORS_PER_BLOCK"), (.ivar "@block"), (.int 0)])

/-- `class RubyFS` の `def write_block(block)` -/
def RubyFS.«write_block» : MethodDef where
  name := "write_block"
  params := ["block"]
  body := (.send (.ivar "@disk") "write" [(.binop .mul (.var "block") (.const "RubyFS::SECTORS_PER_BLOCK")), (.const "RubyFS::SECTORS_PER_BLOCK"), (.ivar "@block"), (.int 0)])

/-- `class RubyFS` の `def copy_to_text(text, offset, count)` -/
def RubyFS.«copy_to_text» : MethodDef where
  name := "copy_to_text"
  params := ["text", "offset", "count"]
  body := (.seq (.assign "index" (.int 0)) (.whileLoop (.binop .lt (.var "index") (.var "count")) (.seq (.send (.var "text") "[]=" [(.binop .add (.var "offset") (.var "index")), (.send (.send (.ivar "@block") "[]" [(.var "index")]) "%fresh" [(.str "chr")])]) (.assign "index" (.binop .add (.var "index") (.int 1))))))

/-- `class RubyFS` の `def copy_from_text(text, offset)` -/
def RubyFS.«copy_from_text» : MethodDef where
  name := "copy_from_text"
  params := ["text", "offset"]
  body := (.seq (.assign "count" (.send (.arr [(.binop .sub (.send (.var "text") "bytesize" []) (.var "offset")), (.const "RubyFS::BLOCK_BYTES")]) "min" [])) (.seq (.assign "index" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "index") (.var "count")) (.seq (.send (.ivar "@block") "[]=" [(.var "index"), (.send (.var "text") "getbyte" [(.binop .add (.var "offset") (.var "index"))])]) (.assign "index" (.binop .add (.var "index") (.int 1))))) (.whileLoop (.binop .lt (.var "index") (.const "RubyFS::BLOCK_BYTES")) (.seq (.send (.ivar "@block") "[]=" [(.var "index"), (.int 0)]) (.assign "index" (.binop .add (.var "index") (.int 1))))))))

/-- `class RubyFS` の `def get32(bytes, offset)` -/
def RubyFS.«get32» : MethodDef where
  name := "get32"
  params := ["bytes", "offset"]
  body := (.send (.send (.send (.send (.var "bytes") "[]" [(.var "offset")]) "|" [(.send (.send (.var "bytes") "[]" [(.binop .add (.var "offset") (.int 1))]) "<<" [(.int 8)])]) "|" [(.send (.send (.var "bytes") "[]" [(.binop .add (.var "offset") (.int 2))]) "<<" [(.int 16)])]) "|" [(.send (.send (.var "bytes") "[]" [(.binop .add (.var "offset") (.int 3))]) "<<" [(.int 24)])])

/-- `class RubyFS` の `def put32(bytes, offset, value)` -/
def RubyFS.«put32» : MethodDef where
  name := "put32"
  params := ["bytes", "offset", "value"]
  body := (.seq (.send (.var "bytes") "[]=" [(.var "offset"), (.send (.var "value") "&" [(.int 255)])]) (.seq (.send (.var "bytes") "[]=" [(.binop .add (.var "offset") (.int 1)), (.send (.send (.var "value") ">>" [(.int 8)]) "&" [(.int 255)])]) (.seq (.send (.var "bytes") "[]=" [(.binop .add (.var "offset") (.int 2)), (.send (.send (.var "value") ">>" [(.int 16)]) "&" [(.int 255)])]) (.send (.var "bytes") "[]=" [(.binop .add (.var "offset") (.int 3)), (.send (.send (.var "value") ">>" [(.int 24)]) "&" [(.int 255)])]))))

/-- `class RubyFS` の `def block_checksum(count)` -/
def RubyFS.«block_checksum» : MethodDef where
  name := "block_checksum"
  params := ["count"]
  body := (.seq (.assign "sum" (.const "RubyFS::CHECKSUM_SEED")) (.seq (.sendBlock (.var "count") "times" [] ["index"] ["index"] (.assign "sum" (.send (.binop .mul (.send (.var "sum") "^" [(.send (.ivar "@block") "[]" [(.var "index")])]) (.const "RubyFS::CHECKSUM_PRIME")) "&" [(.int 4294967295)]))) (.var "sum")))

/-- `class RubyFS` の `def self.checksum(text)` -/
def RubyFS.«self.checksum» : MethodDef where
  name := "checksum"
  params := ["text"]
  body := (.seq (.assign "sum" (.const "RubyFS::CHECKSUM_SEED")) (.seq (.assign "index" (.int 0)) (.seq (.assign "size" (.send (.var "text") "bytesize" [])) (.seq (.whileLoop (.binop .lt (.var "index") (.var "size")) (.seq (.assign "sum" (.send (.binop .mul (.send (.var "sum") "^" [(.send (.var "text") "getbyte" [(.var "index")])]) (.const "RubyFS::CHECKSUM_PRIME")) "&" [(.int 4294967295)])) (.assign "index" (.binop .add (.var "index") (.int 1))))) (.var "sum")))))

/-- `class RubyFS` の `def self.blocks_for(bytes)` -/
def RubyFS.«self.blocks_for» : MethodDef where
  name := "blocks_for"
  params := ["bytes"]
  body := (.binop .div (.binop .sub (.binop .add (.var "bytes") (.const "RubyFS::BLOCK_BYTES")) (.int 1)) (.const "RubyFS::BLOCK_BYTES"))

/-- `class RubyFS` -/
def «RubyFS» : ClassDef where
  name := "RubyFS"
  members := [.defn RubyFS.«initialize», .defn RubyFS.«state», .defn RubyFS.«ready?», .defn RubyFS.«formatted_now?», .defn RubyFS.«free_bytes», .defn RubyFS.«capacity_bytes», .defn RubyFS.«mount», .defn RubyFS.«format», .defn RubyFS.«name_at», .defn RubyFS.«read_file», .defn RubyFS.«intact?», .defn RubyFS.«begin_save», .defn RubyFS.«saving?», .defn RubyFS.«save_step», .defn RubyFS.«remove», .defn RubyFS.«flush», .defn RubyFS.«blocks_on_disk», .defn RubyFS.«plan_layout», .defn RubyFS.«large_enough?», .defn RubyFS.«reset_contents», .defn RubyFS.«mounted_state», .defn RubyFS.«magic?», .defn RubyFS.«blank?», .defn RubyFS.«load_volume», .defn RubyFS.«superblock_valid?», .defn RubyFS.«load_directory», .defn RubyFS.«name_in_block», .defn RubyFS.«load_table», .defn RubyFS.«names_unique?», .defn RubyFS.«chains_valid?», .defn RubyFS.«chain_valid?», .defn RubyFS.«free_unclaimed_blocks», .defn RubyFS.«write_empty_volume», .defn RubyFS.«enter_in_directory», .defn RubyFS.«allocate», .defn RubyFS.«release», .defn RubyFS.«slot_of», .defn RubyFS.«set_entry», .defn RubyFS.«write_directory_sector», .defn RubyFS.«mark_table», .defn RubyFS.«write_dirty_table», .defn RubyFS.«write_table_sector», .defn RubyFS.«read_block», .defn RubyFS.«write_block», .defn RubyFS.«copy_to_text», .defn RubyFS.«copy_from_text», .defn RubyFS.«get32», .defn RubyFS.«put32», .defn RubyFS.«block_checksum»]
  smethods := [RubyFS.«self.checksum», RubyFS.«self.blocks_for»]

/-- `tests/programs/rubyos_rubyfs.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «AtaDisk»,
  .expr (.constSet "AtaDisk::SECTOR_BYTES" (.int 512)),
  .classDef «MemoryDisk»,
  .classDef «RubyFS»,
  .expr (.constSet "RubyFS::MAGIC" (.str "RubyOSFS")),
  .expr (.constSet "RubyFS::VERSION" (.int 1)),
  .expr (.constSet "RubyFS::BLOCK_BYTES" (.int 4096)),
  .expr (.constSet "RubyFS::SECTORS_PER_BLOCK" (.binop .div (.const "RubyFS::BLOCK_BYTES") (.const "AtaDisk::SECTOR_BYTES"))),
  .expr (.constSet "RubyFS::MIN_BLOCKS" (.int 64)),
  .expr (.constSet "RubyFS::MAX_BLOCKS" (.int 16384)),
  .expr (.constSet "RubyFS::DIRECTORY_START" (.int 1)),
  .expr (.constSet "RubyFS::DIRECTORY_BLOCKS" (.int 2)),
  .expr (.constSet "RubyFS::ENTRY_BYTES" (.int 64)),
  .expr (.constSet "RubyFS::NAME_BYTES" (.int 48)),
  .expr (.constSet "RubyFS::ENTRIES_PER_BLOCK" (.binop .div (.const "RubyFS::BLOCK_BYTES") (.const "RubyFS::ENTRY_BYTES"))),
  .expr (.constSet "RubyFS::ENTRIES_PER_SECTOR" (.binop .div (.const "AtaDisk::SECTOR_BYTES") (.const "RubyFS::ENTRY_BYTES"))),
  .expr (.constSet "RubyFS::MAX_FILES" (.binop .mul (.const "RubyFS::DIRECTORY_BLOCKS") (.const "RubyFS::ENTRIES_PER_BLOCK"))),
  .expr (.constSet "RubyFS::TABLE_START" (.binop .add (.const "RubyFS::DIRECTORY_START") (.const "RubyFS::DIRECTORY_BLOCKS"))),
  .expr (.constSet "RubyFS::TABLE_ENTRY_BYTES" (.int 4)),
  .expr (.constSet "RubyFS::TABLE_ENTRIES_PER_BLOCK" (.binop .div (.const "RubyFS::BLOCK_BYTES") (.const "RubyFS::TABLE_ENTRY_BYTES"))),
  .expr (.constSet "RubyFS::TABLE_ENTRIES_PER_SECTOR" (.binop .div (.const "AtaDisk::SECTOR_BYTES") (.const "RubyFS::TABLE_ENTRY_BYTES"))),
  .expr (.constSet "RubyFS::FREE" (.int 0)),
  .expr (.constSet "RubyFS::END_OF_FILE" (.int 4294967295)),
  .expr (.constSet "RubyFS::VERSION_AT" (.int 8)),
  .expr (.constSet "RubyFS::BLOCK_BYTES_AT" (.int 12)),
  .expr (.constSet "RubyFS::TOTAL_BLOCKS_AT" (.int 16)),
  .expr (.constSet "RubyFS::DIRECTORY_START_AT" (.int 20)),
  .expr (.constSet "RubyFS::DIRECTORY_BLOCKS_AT" (.int 24)),
  .expr (.constSet "RubyFS::TABLE_START_AT" (.int 28)),
  .expr (.constSet "RubyFS::TABLE_BLOCKS_AT" (.int 32)),
  .expr (.constSet "RubyFS::DATA_START_AT" (.int 36)),
  .expr (.constSet "RubyFS::SUPERBLOCK_CHECKSUM_AT" (.int 40)),
  .expr (.constSet "RubyFS::SIZE_AT" (.int 48)),
  .expr (.constSet "RubyFS::FIRST_BLOCK_AT" (.int 52)),
  .expr (.constSet "RubyFS::CHECKSUM_AT" (.int 56)),
  .expr (.constSet "RubyFS::BLANK_CHECK_BLOCKS" (.int 32)),
  .expr (.constSet "RubyFS::CHECKSUM_SEED" (.int 2166136261)),
  .expr (.constSet "RubyFS::CHECKSUM_PRIME" (.int 16777619)),
  .expr (.constSet "RubyFS::NO_DISK" (.int 0)),
  .expr (.constSet "RubyFS::READY" (.int 1)),
  .expr (.constSet "RubyFS::FOREIGN" (.int 2)),
  .expr (.constSet "RubyFS::DAMAGED" (.int 3)),
  .expr (.constSet "RubyFS::FAILED" (.int 4)),
  .expr (.constSet "RubyFS::STARTED" (.int 0)),
  .expr (.constSet "RubyFS::NO_SPACE" (.int 1)),
  .expr (.constSet "RubyFS::DIRECTORY_FULL" (.int 2)),
  .expr (.constSet "RubyFS::BAD_NAME" (.int 3)),
  .expr (.puts [(.call "RubyFS.blocks_for" [(.int 0)])]),
  .expr (.puts [(.call "RubyFS.blocks_for" [(.int 4096)])]),
  .expr (.puts [(.call "RubyFS.blocks_for" [(.int 5000)])]),
  .expr (.puts [(.call "RubyFS.checksum" [(.str "")])]),
  .expr (.puts [(.call "RubyFS.checksum" [(.str "RubyOS")])]),
  .expr (.assign "fs" (.new "RubyFS" [(.new "MemoryDisk" [(.int 0)])])),
  .expr (.puts [(.send (.var "fs") "state" [])]),
  .expr (.puts [(.send (.var "fs") "free_bytes" [])])]

end SpinelSem.FromRuby.RubyosRubyfs

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.RubyosRubyfs.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class MemoryDisk` の `def initialize(sectors)` を翻訳した Lean のコード。 -/
def MemoryDisk.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@sectors" (← var "sectors")
  ivarSet "@data" (← hashLit [.nil])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem MemoryDisk.«initialize_eq» (call : Callee) : denote call RubyosRubyfs.MemoryDisk.«initialize».body = MemoryDisk.«initialize» call := by
  simp only [RubyosRubyfs.MemoryDisk.«initialize», MemoryDisk.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class MemoryDisk` の `def present?()` を翻訳した Lean のコード。 -/
def MemoryDisk.«present?» (call : Callee) : RubyM Value := do
  pure (.bool true)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem MemoryDisk.«present?_eq» (call : Callee) : denote call RubyosRubyfs.MemoryDisk.«present?».body = MemoryDisk.«present?» call := by
  simp only [RubyosRubyfs.MemoryDisk.«present?», MemoryDisk.«present?», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class MemoryDisk` の `def failed?()` を翻訳した Lean のコード。 -/
def MemoryDisk.«failed?» (call : Callee) : RubyM Value := do
  pure (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem MemoryDisk.«failed?_eq» (call : Callee) : denote call RubyosRubyfs.MemoryDisk.«failed?».body = MemoryDisk.«failed?» call := by
  simp only [RubyosRubyfs.MemoryDisk.«failed?», MemoryDisk.«failed?», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class MemoryDisk` の `def sectors()` を翻訳した Lean のコード。 -/
def MemoryDisk.«sectors» (call : Callee) : RubyM Value := do
  ivar "@sectors"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem MemoryDisk.«sectors_eq» (call : Callee) : denote call RubyosRubyfs.MemoryDisk.«sectors».body = MemoryDisk.«sectors» call := by
  simp only [RubyosRubyfs.MemoryDisk.«sectors», MemoryDisk.«sectors», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class MemoryDisk` の `def flush()` を翻訳した Lean のコード。 -/
def MemoryDisk.«flush» (call : Callee) : RubyM Value := do
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem MemoryDisk.«flush_eq» (call : Callee) : denote call RubyosRubyfs.MemoryDisk.«flush».body = MemoryDisk.«flush» call := by
  simp only [RubyosRubyfs.MemoryDisk.«flush», MemoryDisk.«flush», denote_unfold] <;> rfl

/-- `class MemoryDisk` の `def read(lba, count, into, offset)` を翻訳した Lean のコード。 -/
def MemoryDisk.«read» (call : Callee) : RubyM Value := do
  sendBlock call (← var "count") "times" [] (blockM ["s"] ["s", "sector", "base"] (do
    let _ ← assign "sector" (← dispatch call (← ivar "@data") "[]" [← binop .add (← var "lba") (← var "s")])
    let _ ← assign "base" (← binop .add (← var "offset") (← binop .mul (← var "s") (← lit 512)))
    sendBlock call (← lit 512) "times" [] (blockM ["i"] ["i"] (do
      dispatch call (← var "into") "[]=" [← binop .add (← var "base") (← var "i"), ← (if (← var "sector").truthy then (do dispatch call (← var "sector") "[]" [← var "i"]) else (do lit 0))]
    ))
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem MemoryDisk.«read_eq» (call : Callee) : denote call RubyosRubyfs.MemoryDisk.«read».body = MemoryDisk.«read» call := by
  simp only [RubyosRubyfs.MemoryDisk.«read», MemoryDisk.«read», denote_unfold] <;> rfl

/-- `class MemoryDisk` の `def write(lba, count, from, offset)` を翻訳した Lean のコード。 -/
def MemoryDisk.«write» (call : Callee) : RubyM Value := do
  sendBlock call (← var "count") "times" [] (blockM ["s"] ["s"] (do
    dispatch call (← ivar "@data") "[]=" [← binop .add (← var "lba") (← var "s"), ← dispatch call (← var "from") "[]" [← binop .add (← var "offset") (← binop .mul (← var "s") (← lit 512)), ← lit 512]]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem MemoryDisk.«write_eq» (call : Callee) : denote call RubyosRubyfs.MemoryDisk.«write».body = MemoryDisk.«write» call := by
  simp only [RubyosRubyfs.MemoryDisk.«write», MemoryDisk.«write», denote_unfold] <;> rfl

/-- `class RubyFS` の `def initialize(disk)` を翻訳した Lean のコード。 -/
def RubyFS.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@disk" (← var "disk")
  let _ ← ivarSet "@state" (← constM "RubyFS::NO_DISK")
  let _ ← ivarSet "@formatted_now" (.bool false)
  let _ ← ivarSet "@block" (← binop .mul (← arrLit [← lit 0]) (← constM "RubyFS::BLOCK_BYTES"))
  let _ ← ivarSet "@sector" (← binop .mul (← arrLit [← lit 0]) (← constM "AtaDisk::SECTOR_BYTES"))
  let _ ← ivarSet "@saving" (.bool false)
  let _ ← ivarSet "@save_name" (← strLit "")
  let _ ← ivarSet "@save_text" (← strLit "")
  let _ ← ivarSet "@save_blocks" (← arrLit [← lit 0])
  let _ ← ivarSet "@save_index" (← lit 0)
  let _ ← dispatch call (← selfVal) "plan_layout" [← lit 0]
  dispatch call (← selfVal) "reset_contents" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«initialize_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«initialize».body = RubyFS.«initialize» call := by
  simp only [RubyosRubyfs.RubyFS.«initialize», RubyFS.«initialize», denote_unfold] <;> rfl

/-- `class RubyFS` の `def state()` を翻訳した Lean のコード。 -/
def RubyFS.«state» (call : Callee) : RubyM Value := do
  if (← dispatch call (← ivar "@disk") "failed?" []).truthy then
    constM "RubyFS::FAILED"
  else
    ivar "@state"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«state_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«state».body = RubyFS.«state» call := by
  simp only [RubyosRubyfs.RubyFS.«state», RubyFS.«state», denote_unfold] <;> rfl

/-- `class RubyFS` の `def ready?()` を翻訳した Lean のコード。 -/
def RubyFS.«ready?» (call : Callee) : RubyM Value := do
  binop .eq (← dispatch call (← selfVal) "state" []) (← constM "RubyFS::READY")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«ready?_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«ready?».body = RubyFS.«ready?» call := by
  simp only [RubyosRubyfs.RubyFS.«ready?», RubyFS.«ready?», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class RubyFS` の `def formatted_now?()` を翻訳した Lean のコード。 -/
def RubyFS.«formatted_now?» (call : Callee) : RubyM Value := do
  ivar "@formatted_now"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«formatted_now?_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«formatted_now?».body = RubyFS.«formatted_now?» call := by
  simp only [RubyosRubyfs.RubyFS.«formatted_now?», RubyFS.«formatted_now?», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class RubyFS` の `def free_bytes()` を翻訳した Lean のコード。 -/
def RubyFS.«free_bytes» (call : Callee) : RubyM Value := do
  binop .mul (← ivar "@free_blocks") (← constM "RubyFS::BLOCK_BYTES")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«free_bytes_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«free_bytes».body = RubyFS.«free_bytes» call := by
  simp only [RubyosRubyfs.RubyFS.«free_bytes», RubyFS.«free_bytes», denote_unfold] <;> rfl

/-- `class RubyFS` の `def capacity_bytes()` を翻訳した Lean のコード。 -/
def RubyFS.«capacity_bytes» (call : Callee) : RubyM Value := do
  binop .mul (← dispatch call (← arrLit [← binop .sub (← ivar "@total_blocks") (← ivar "@data_start"), ← lit 0]) "max" []) (← constM "RubyFS::BLOCK_BYTES")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«capacity_bytes_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«capacity_bytes».body = RubyFS.«capacity_bytes» call := by
  simp only [RubyosRubyfs.RubyFS.«capacity_bytes», RubyFS.«capacity_bytes», denote_unfold] <;> rfl

/-- `class RubyFS` の `def mount()` を翻訳した Lean のコード。 -/
def RubyFS.«mount» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@state" (← dispatch call (← selfVal) "mounted_state" [])
  dispatch call (← selfVal) "state" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«mount_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«mount».body = RubyFS.«mount» call := by
  simp only [RubyosRubyfs.RubyFS.«mount», RubyFS.«mount», denote_unfold] <;> rfl

/-- `class RubyFS` の `def format()` を翻訳した Lean のコード。 -/
def RubyFS.«format» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← ivar "@disk") "present?" []).truthy then (do
      pure .nil
    ) else (do
      returnM .nil
    )
  let _ ← dispatch call (← selfVal) "plan_layout" [← dispatch call (← selfVal) "blocks_on_disk" []]
  let _ ← if (← dispatch call (← selfVal) "large_enough?" []).truthy then (do
      pure .nil
    ) else (do
      returnM .nil
    )
  let _ ← ivarSet "@saving" (.bool false)
  let _ ← ivarSet "@save_text" (← strLit "")
  let _ ← dispatch call (← selfVal) "write_empty_volume" []
  ivarSet "@state" (← constM "RubyFS::READY")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«format_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«format».body = RubyFS.«format» call := by
  simp only [RubyosRubyfs.RubyFS.«format», RubyFS.«format», denote_unfold] <;> rfl

/-- `class RubyFS` の `def name_at(slot)` を翻訳した Lean のコード。 -/
def RubyFS.«name_at» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@names") "[]" [← var "slot"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«name_at_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«name_at».body = RubyFS.«name_at» call := by
  simp only [RubyosRubyfs.RubyFS.«name_at», RubyFS.«name_at», denote_unfold] <;> rfl

/-- `class RubyFS` の `def read_file(slot)` を翻訳した Lean のコード。 -/
def RubyFS.«read_file» (call : Callee) : RubyM Value := do
  let _ ← assign "size" (← dispatch call (← ivar "@sizes") "[]" [← var "slot"])
  let _ ← assign "text" (← dispatch call (← binop .mul (← strLit "\x00") (← var "size")) "%str_new" [])
  let _ ← assign "block" (← dispatch call (← ivar "@firsts") "[]" [← var "slot"])
  let _ ← assign "offset" (← lit 0)
  let _ ← whileM (do binop .lt (← var "offset") (← var "size")) (do
    let _ ← dispatch call (← selfVal) "read_block" [← var "block"]
    let _ ← dispatch call (← selfVal) "copy_to_text" [← var "text", ← var "offset", ← dispatch call (← arrLit [← binop .sub (← var "size") (← var "offset"), ← constM "RubyFS::BLOCK_BYTES"]) "min" []]
    let _ ← assign "offset" (← binop .add (← var "offset") (← constM "RubyFS::BLOCK_BYTES"))
    assign "block" (← dispatch call (← ivar "@table") "[]" [← var "block"])
  )
  var "text"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«read_file_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«read_file».body = RubyFS.«read_file» call := by
  simp only [RubyosRubyfs.RubyFS.«read_file», RubyFS.«read_file», denote_unfold] <;> rfl

/-- `class RubyFS` の `def intact?(slot, text)` を翻訳した Lean のコード。 -/
def RubyFS.«intact?» (call : Callee) : RubyM Value := do
  binop .eq (← call "RubyFS.checksum" [← var "text"]) (← dispatch call (← ivar "@checksums") "[]" [← var "slot"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«intact?_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«intact?».body = RubyFS.«intact?» call := by
  simp only [RubyosRubyfs.RubyFS.«intact?», RubyFS.«intact?», denote_unfold] <;> rfl

/-- `class RubyFS` の `def begin_save(name, text)` を翻訳した Lean のコード。 -/
def RubyFS.«begin_save» (call : Callee) : RubyM Value := do
  let _ ← if (← orM (do orM (do dispatch call (← var "name") "empty?" []) (do binop .gt (← dispatch call (← var "name") "bytesize" []) (← constM "RubyFS::NAME_BYTES"))) (do dispatch call (← var "name") "include?" [← strLit "\x00"])).truthy then (do
      returnM (← constM "RubyFS::BAD_NAME")
    ) else (do
      pure .nil
    )
  let _ ← assign "slot" (← dispatch call (← selfVal) "slot_of" [← var "name"])
  let _ ← if (← andM (do binop .lt (← var "slot") (← lit 0)) (do binop .lt (← dispatch call (← selfVal) "slot_of" [← strLit ""]) (← lit 0))).truthy then (do
      returnM (← constM "RubyFS::DIRECTORY_FULL")
    ) else (do
      pure .nil
    )
  let _ ← assign "needed" (← call "RubyFS.blocks_for" [← dispatch call (← var "text") "bytesize" []])
  let _ ← if (← binop .gt (← var "needed") (← ivar "@free_blocks")).truthy then (do
      let _ ← if (← orM (do binop .lt (← var "slot") (← lit 0)) (do binop .gt (← var "needed") (← binop .add (← ivar "@free_blocks") (← call "RubyFS.blocks_for" [← dispatch call (← ivar "@sizes") "[]" [← var "slot"]])))).truthy then (do
          returnM (← constM "RubyFS::NO_SPACE")
        ) else (do
          pure .nil
        )
      dispatch call (← selfVal) "remove" [← var "name"]
    ) else (do
      pure .nil
    )
  let _ ← ivarSet "@save_name" (← var "name")
  let _ ← ivarSet "@save_text" (← var "text")
  let _ ← ivarSet "@save_blocks" (← dispatch call (← selfVal) "allocate" [← var "needed"])
  let _ ← ivarSet "@save_index" (← lit 0)
  let _ ← ivarSet "@saving" (.bool true)
  constM "RubyFS::STARTED"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«begin_save_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«begin_save».body = RubyFS.«begin_save» call := by
  simp only [RubyosRubyfs.RubyFS.«begin_save», RubyFS.«begin_save», denote_unfold] <;> rfl

/-- `class RubyFS` の `def saving?()` を翻訳した Lean のコード。 -/
def RubyFS.«saving?» (call : Callee) : RubyM Value := do
  andM (do ivar "@saving") (do dispatch call (← selfVal) "ready?" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«saving?_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«saving?».body = RubyFS.«saving?» call := by
  simp only [RubyosRubyfs.RubyFS.«saving?», RubyFS.«saving?», denote_unfold] <;> rfl

/-- `class RubyFS` の `def save_step()` を翻訳した Lean のコード。 -/
def RubyFS.«save_step» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← selfVal) "saving?" []).truthy then (do
      pure .nil
    ) else (do
      returnM .nil
    )
  let _ ← if (← binop .eq (← ivar "@save_index") (← dispatch call (← ivar "@save_blocks") "size" [])).truthy then (do
      returnM (← dispatch call (← selfVal) "enter_in_directory" [])
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← selfVal) "copy_from_text" [← ivar "@save_text", ← binop .mul (← ivar "@save_index") (← constM "RubyFS::BLOCK_BYTES")]
  let _ ← dispatch call (← selfVal) "write_block" [← dispatch call (← ivar "@save_blocks") "[]" [← ivar "@save_index"]]
  ivarSet "@save_index" (← binop .add (← ivar "@save_index") (← lit 1))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«save_step_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«save_step».body = RubyFS.«save_step» call := by
  simp only [RubyosRubyfs.RubyFS.«save_step», RubyFS.«save_step», denote_unfold] <;> rfl

/-- `class RubyFS` の `def remove(name)` を翻訳した Lean のコード。 -/
def RubyFS.«remove» (call : Callee) : RubyM Value := do
  let _ ← assign "slot" (← dispatch call (← selfVal) "slot_of" [← var "name"])
  let _ ← if (← binop .lt (← var "slot") (← lit 0)).truthy then (do
      returnM .nil
    ) else (do
      pure .nil
    )
  let _ ← assign "first" (← dispatch call (← ivar "@firsts") "[]" [← var "slot"])
  let _ ← assign "blocks" (← call "RubyFS.blocks_for" [← dispatch call (← ivar "@sizes") "[]" [← var "slot"]])
  let _ ← dispatch call (← selfVal) "set_entry" [← var "slot", ← strLit "", ← lit 0, ← lit 0, ← lit 0]
  let _ ← dispatch call (← selfVal) "write_directory_sector" [← var "slot"]
  let _ ← dispatch call (← selfVal) "release" [← var "first", ← var "blocks"]
  dispatch call (← selfVal) "write_dirty_table" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«remove_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«remove».body = RubyFS.«remove» call := by
  simp only [RubyosRubyfs.RubyFS.«remove», RubyFS.«remove», denote_unfold] <;> rfl

/-- `class RubyFS` の `def flush()` を翻訳した Lean のコード。 -/
def RubyFS.«flush» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@disk") "flush" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«flush_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«flush».body = RubyFS.«flush» call := by
  simp only [RubyosRubyfs.RubyFS.«flush», RubyFS.«flush», denote_unfold] <;> rfl

/-- `class RubyFS` の `def blocks_on_disk()` を翻訳した Lean のコード。 -/
def RubyFS.«blocks_on_disk» (call : Callee) : RubyM Value := do
  binop .div (← dispatch call (← ivar "@disk") "sectors" []) (← constM "RubyFS::SECTORS_PER_BLOCK")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«blocks_on_disk_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«blocks_on_disk».body = RubyFS.«blocks_on_disk» call := by
  simp only [RubyosRubyfs.RubyFS.«blocks_on_disk», RubyFS.«blocks_on_disk», denote_unfold] <;> rfl

/-- `class RubyFS` の `def plan_layout(blocks)` を翻訳した Lean のコード。 -/
def RubyFS.«plan_layout» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@total_blocks" (← dispatch call (← arrLit [← var "blocks", ← constM "RubyFS::MAX_BLOCKS"]) "min" [])
  let _ ← ivarSet "@table_blocks" (← call "RubyFS.blocks_for" [← binop .mul (← ivar "@total_blocks") (← constM "RubyFS::TABLE_ENTRY_BYTES")])
  ivarSet "@data_start" (← binop .add (← constM "RubyFS::TABLE_START") (← ivar "@table_blocks"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«plan_layout_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«plan_layout».body = RubyFS.«plan_layout» call := by
  simp only [RubyosRubyfs.RubyFS.«plan_layout», RubyFS.«plan_layout», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class RubyFS` の `def large_enough?()` を翻訳した Lean のコード。 -/
def RubyFS.«large_enough?» (call : Callee) : RubyM Value := do
  binop .ge (← ivar "@total_blocks") (← constM "RubyFS::MIN_BLOCKS")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«large_enough?_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«large_enough?».body = RubyFS.«large_enough?» call := by
  simp only [RubyosRubyfs.RubyFS.«large_enough?», RubyFS.«large_enough?», denote_unfold] <;> rfl

/-- `class RubyFS` の `def reset_contents()` を翻訳した Lean のコード。 -/
def RubyFS.«reset_contents» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@names" (← binop .mul (← arrLit [← strLit ""]) (← constM "RubyFS::MAX_FILES"))
  let _ ← ivarSet "@sizes" (← binop .mul (← arrLit [← lit 0]) (← constM "RubyFS::MAX_FILES"))
  let _ ← ivarSet "@firsts" (← binop .mul (← arrLit [← lit 0]) (← constM "RubyFS::MAX_FILES"))
  let _ ← ivarSet "@checksums" (← binop .mul (← arrLit [← lit 0]) (← constM "RubyFS::MAX_FILES"))
  let _ ← ivarSet "@table" (← binop .mul (← arrLit [← constM "RubyFS::FREE"]) (← ivar "@total_blocks"))
  let _ ← ivarSet "@table_dirty" (← binop .mul (← arrLit [(.bool false)]) (← binop .mul (← ivar "@table_blocks") (← constM "RubyFS::SECTORS_PER_BLOCK")))
  let _ ← ivarSet "@claimed" (← binop .mul (← arrLit [(.bool false)]) (← ivar "@total_blocks"))
  let _ ← ivarSet "@free_blocks" (← dispatch call (← arrLit [← binop .sub (← ivar "@total_blocks") (← ivar "@data_start"), ← lit 0]) "max" [])
  ivarSet "@next_search" (← ivar "@data_start")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«reset_contents_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«reset_contents».body = RubyFS.«reset_contents» call := by
  simp only [RubyosRubyfs.RubyFS.«reset_contents», RubyFS.«reset_contents», denote_unfold] <;> rfl

/-- `class RubyFS` の `def mounted_state()` を翻訳した Lean のコード。 -/
def RubyFS.«mounted_state» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← ivar "@disk") "present?" []).truthy then (do
      pure .nil
    ) else (do
      returnM (← constM "RubyFS::NO_DISK")
    )
  let _ ← dispatch call (← selfVal) "read_block" [← lit 0]
  let _ ← if (← dispatch call (← selfVal) "magic?" []).truthy then (do
      returnM (← dispatch call (← selfVal) "load_volume" [])
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← selfVal) "plan_layout" [← dispatch call (← selfVal) "blocks_on_disk" []]
  let _ ← if (← andM (do dispatch call (← selfVal) "large_enough?" []) (do dispatch call (← selfVal) "blank?" [])).truthy then (do
      pure .nil
    ) else (do
      returnM (← constM "RubyFS::FOREIGN")
    )
  let _ ← dispatch call (← selfVal) "write_empty_volume" []
  let _ ← ivarSet "@formatted_now" (.bool true)
  constM "RubyFS::READY"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«mounted_state_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«mounted_state».body = RubyFS.«mounted_state» call := by
  simp only [RubyosRubyfs.RubyFS.«mounted_state», RubyFS.«mounted_state», denote_unfold] <;> rfl

/-- `class RubyFS` の `def magic?()` を翻訳した Lean のコード。 -/
def RubyFS.«magic?» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← dispatch call (← constM "RubyFS::MAGIC") "bytesize" []) "times" [] (blockM ["index"] ["index"] (do
    if (← binop .ne (← dispatch call (← ivar "@block") "[]" [← var "index"]) (← dispatch call (← constM "RubyFS::MAGIC") "getbyte" [← var "index"])).truthy then
      returnM (.bool false)
    else
      pure .nil
  ))
  pure (.bool true)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«magic?_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«magic?».body = RubyFS.«magic?» call := by
  simp only [RubyosRubyfs.RubyFS.«magic?», RubyFS.«magic?», denote_unfold] <;> rfl

/-- `class RubyFS` の `def blank?()` を翻訳した Lean のコード。 -/
def RubyFS.«blank?» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← constM "RubyFS::BLANK_CHECK_BLOCKS") "times" [] (blockM ["block"] ["block"] (do
    let _ ← dispatch call (← selfVal) "read_block" [← var "block"]
    if (← orM (do dispatch call (← ivar "@disk") "failed?" []) (do sendBlock call (← ivar "@block") "any?" [] (blockM ["byte"] ["byte"] (do
      binop .ne (← var "byte") (← lit 0)
    )))).truthy then
      returnM (.bool false)
    else
      pure .nil
  ))
  pure (.bool true)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«blank?_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«blank?».body = RubyFS.«blank?» call := by
  simp only [RubyosRubyfs.RubyFS.«blank?», RubyFS.«blank?», denote_unfold] <;> rfl

/-- `class RubyFS` の `def load_volume()` を翻訳した Lean のコード。 -/
def RubyFS.«load_volume» (call : Callee) : RubyM Value := do
  let _ ← if (← dispatch call (← selfVal) "superblock_valid?" []).truthy then (do
      pure .nil
    ) else (do
      returnM (← constM "RubyFS::DAMAGED")
    )
  let _ ← dispatch call (← selfVal) "reset_contents" []
  let _ ← dispatch call (← selfVal) "load_directory" []
  let _ ← dispatch call (← selfVal) "load_table" []
  let _ ← if (← dispatch call (← ivar "@disk") "failed?" []).truthy then (do
      returnM (← constM "RubyFS::FAILED")
    ) else (do
      pure .nil
    )
  let _ ← if (← andM (do dispatch call (← selfVal) "names_unique?" []) (do dispatch call (← selfVal) "chains_valid?" [])).truthy then (do
      pure .nil
    ) else (do
      returnM (← constM "RubyFS::DAMAGED")
    )
  let _ ← dispatch call (← selfVal) "free_unclaimed_blocks" []
  constM "RubyFS::READY"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«load_volume_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«load_volume».body = RubyFS.«load_volume» call := by
  simp only [RubyosRubyfs.RubyFS.«load_volume», RubyFS.«load_volume», denote_unfold] <;> rfl

/-- `class RubyFS` の `def superblock_valid?()` を翻訳した Lean のコード。 -/
def RubyFS.«superblock_valid?» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .ne (← dispatch call (← selfVal) "get32" [← ivar "@block", ← constM "RubyFS::SUPERBLOCK_CHECKSUM_AT"]) (← dispatch call (← selfVal) "block_checksum" [← constM "RubyFS::SUPERBLOCK_CHECKSUM_AT"])).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← assign "total" (← dispatch call (← selfVal) "get32" [← ivar "@block", ← constM "RubyFS::TOTAL_BLOCKS_AT"])
  let _ ← if (← orM (do binop .gt (← var "total") (← dispatch call (← selfVal) "blocks_on_disk" [])) (do binop .gt (← var "total") (← constM "RubyFS::MAX_BLOCKS"))).truthy then (do
      returnM (.bool false)
    ) else (do
      pure .nil
    )
  let _ ← dispatch call (← selfVal) "plan_layout" [← var "total"]
  andM (do andM (do andM (do andM (do andM (do andM (do andM (do dispatch call (← selfVal) "large_enough?" []) (do binop .eq (← dispatch call (← selfVal) "get32" [← ivar "@block", ← constM "RubyFS::VERSION_AT"]) (← constM "RubyFS::VERSION"))) (do binop .eq (← dispatch call (← selfVal) "get32" [← ivar "@block", ← constM "RubyFS::BLOCK_BYTES_AT"]) (← constM "RubyFS::BLOCK_BYTES"))) (do binop .eq (← dispatch call (← selfVal) "get32" [← ivar "@block", ← constM "RubyFS::DIRECTORY_START_AT"]) (← constM "RubyFS::DIRECTORY_START"))) (do binop .eq (← dispatch call (← selfVal) "get32" [← ivar "@block", ← constM "RubyFS::DIRECTORY_BLOCKS_AT"]) (← constM "RubyFS::DIRECTORY_BLOCKS"))) (do binop .eq (← dispatch call (← selfVal) "get32" [← ivar "@block", ← constM "RubyFS::TABLE_START_AT"]) (← constM "RubyFS::TABLE_START"))) (do binop .eq (← dispatch call (← selfVal) "get32" [← ivar "@block", ← constM "RubyFS::TABLE_BLOCKS_AT"]) (← ivar "@table_blocks"))) (do binop .eq (← dispatch call (← selfVal) "get32" [← ivar "@block", ← constM "RubyFS::DATA_START_AT"]) (← ivar "@data_start"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«superblock_valid?_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«superblock_valid?».body = RubyFS.«superblock_valid?» call := by
  simp only [RubyosRubyfs.RubyFS.«superblock_valid?», RubyFS.«superblock_valid?», denote_unfold] <;> rfl

/-- `class RubyFS` の `def load_directory()` を翻訳した Lean のコード。 -/
def RubyFS.«load_directory» (call : Callee) : RubyM Value := do
  sendBlock call (← constM "RubyFS::DIRECTORY_BLOCKS") "times" [] (blockM ["block"] ["block"] (do
    let _ ← dispatch call (← selfVal) "read_block" [← binop .add (← constM "RubyFS::DIRECTORY_START") (← var "block")]
    sendBlock call (← constM "RubyFS::ENTRIES_PER_BLOCK") "times" [] (blockM ["index"] ["index", "entry"] (do
      let _ ← assign "entry" (← binop .mul (← var "index") (← constM "RubyFS::ENTRY_BYTES"))
      dispatch call (← selfVal) "set_entry" [← binop .add (← binop .mul (← var "block") (← constM "RubyFS::ENTRIES_PER_BLOCK")) (← var "index"), ← dispatch call (← selfVal) "name_in_block" [← var "entry"], ← dispatch call (← selfVal) "get32" [← ivar "@block", ← binop .add (← var "entry") (← constM "RubyFS::SIZE_AT")], ← dispatch call (← selfVal) "get32" [← ivar "@block", ← binop .add (← var "entry") (← constM "RubyFS::FIRST_BLOCK_AT")], ← dispatch call (← selfVal) "get32" [← ivar "@block", ← binop .add (← var "entry") (← constM "RubyFS::CHECKSUM_AT")]]
    ))
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«load_directory_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«load_directory».body = RubyFS.«load_directory» call := by
  simp only [RubyosRubyfs.RubyFS.«load_directory», RubyFS.«load_directory», denote_unfold] <;> rfl

/-- `class RubyFS` の `def name_in_block(offset)` を翻訳した Lean のコード。 -/
def RubyFS.«name_in_block» (call : Callee) : RubyM Value := do
  let _ ← assign "length" (← lit 0)
  let _ ← whileM (do andM (do binop .lt (← var "length") (← constM "RubyFS::NAME_BYTES")) (do binop .ne (← dispatch call (← ivar "@block") "[]" [← binop .add (← var "offset") (← var "length")]) (← lit 0))) (do
    assign "length" (← binop .add (← var "length") (← lit 1))
  )
  let _ ← assign "name" (← dispatch call (← binop .mul (← strLit "\x00") (← var "length")) "%str_new" [])
  let _ ← sendBlock call (← var "length") "times" [] (blockM ["index"] ["index"] (do
    dispatch call (← var "name") "[]=" [← var "index", ← dispatch call (← dispatch call (← ivar "@block") "[]" [← binop .add (← var "offset") (← var "index")]) "%fresh" [← strLit "chr"]]
  ))
  var "name"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«name_in_block_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«name_in_block».body = RubyFS.«name_in_block» call := by
  simp only [RubyosRubyfs.RubyFS.«name_in_block», RubyFS.«name_in_block», denote_unfold] <;> rfl

/-- `class RubyFS` の `def load_table()` を翻訳した Lean のコード。 -/
def RubyFS.«load_table» (call : Callee) : RubyM Value := do
  sendBlock call (← ivar "@table_blocks") "times" [] (blockM ["block"] ["block", "first", "count"] (do
    let _ ← dispatch call (← selfVal) "read_block" [← binop .add (← constM "RubyFS::TABLE_START") (← var "block")]
    let _ ← assign "first" (← binop .mul (← var "block") (← constM "RubyFS::TABLE_ENTRIES_PER_BLOCK"))
    let _ ← assign "count" (← dispatch call (← arrLit [← constM "RubyFS::TABLE_ENTRIES_PER_BLOCK", ← binop .sub (← ivar "@total_blocks") (← var "first")]) "min" [])
    sendBlock call (← var "count") "times" [] (blockM ["index"] ["index"] (do
      dispatch call (← ivar "@table") "[]=" [← binop .add (← var "first") (← var "index"), ← dispatch call (← selfVal) "get32" [← ivar "@block", ← binop .mul (← var "index") (← constM "RubyFS::TABLE_ENTRY_BYTES")]]
    ))
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«load_table_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«load_table».body = RubyFS.«load_table» call := by
  simp only [RubyosRubyfs.RubyFS.«load_table», RubyFS.«load_table», denote_unfold] <;> rfl

/-- `class RubyFS` の `def names_unique?()` を翻訳した Lean のコード。 -/
def RubyFS.«names_unique?» (call : Callee) : RubyM Value := do
  let _ ← assign "used" (← sendBlock call (← (if (← isAM "Hash" (← assign "%sym0" (← ivar "@names"))).truthy then (do dispatch call (← var "%sym0") "%sym_hash_two" []) else (do var "%sym0"))) "reject" [] (blockM ["__sym_x"] ["__sym_x"] (do
    dispatch call (← var "__sym_x") "empty?" []
  )))
  binop .eq (← dispatch call (← dispatch call (← var "used") "uniq" []) "size" []) (← dispatch call (← var "used") "size" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«names_unique?_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«names_unique?».body = RubyFS.«names_unique?» call := by
  simp only [RubyosRubyfs.RubyFS.«names_unique?», RubyFS.«names_unique?», denote_unfold] <;> rfl

/-- `class RubyFS` の `def chains_valid?()` を翻訳した Lean のコード。 -/
def RubyFS.«chains_valid?» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← constM "RubyFS::MAX_FILES") "times" [] (blockM ["slot"] ["slot"] (do
    let _ ← if (← dispatch call (← dispatch call (← ivar "@names") "[]" [← var "slot"]) "empty?" []).truthy then (do
        nextM .nil
      ) else (do
        pure .nil
      )
    if (← dispatch call (← selfVal) "chain_valid?" [← var "slot"]).truthy then
      pure .nil
    else
      returnM (.bool false)
  ))
  pure (.bool true)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«chains_valid?_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«chains_valid?».body = RubyFS.«chains_valid?» call := by
  simp only [RubyosRubyfs.RubyFS.«chains_valid?», RubyFS.«chains_valid?», denote_unfold] <;> rfl

/-- `class RubyFS` の `def chain_valid?(slot)` を翻訳した Lean のコード。 -/
def RubyFS.«chain_valid?» (call : Callee) : RubyM Value := do
  let _ ← assign "needed" (← call "RubyFS.blocks_for" [← dispatch call (← ivar "@sizes") "[]" [← var "slot"]])
  let _ ← assign "block" (← dispatch call (← ivar "@firsts") "[]" [← var "slot"])
  let _ ← if (← binop .eq (← var "needed") (← lit 0)).truthy then (do
      returnM (← binop .eq (← var "block") (← lit 0))
    ) else (do
      pure .nil
    )
  let _ ← sendBlock call (← var "needed") "times" [] (blockM [] [] (do
    let _ ← if (← orM (do orM (do binop .lt (← var "block") (← ivar "@data_start")) (do binop .ge (← var "block") (← ivar "@total_blocks"))) (do dispatch call (← ivar "@claimed") "[]" [← var "block"])).truthy then (do
        returnM (.bool false)
      ) else (do
        pure .nil
      )
    let _ ← dispatch call (← ivar "@claimed") "[]=" [← var "block", (.bool true)]
    assign "block" (← dispatch call (← ivar "@table") "[]" [← var "block"])
  ))
  binop .eq (← var "block") (← constM "RubyFS::END_OF_FILE")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«chain_valid?_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«chain_valid?».body = RubyFS.«chain_valid?» call := by
  simp only [RubyosRubyfs.RubyFS.«chain_valid?», RubyFS.«chain_valid?», denote_unfold] <;> rfl

/-- `class RubyFS` の `def free_unclaimed_blocks()` を翻訳した Lean のコード。 -/
def RubyFS.«free_unclaimed_blocks» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@free_blocks" (← lit 0)
  let _ ← assign "block" (← ivar "@data_start")
  whileM (do binop .lt (← var "block") (← ivar "@total_blocks")) (do
    let _ ← if (← dispatch call (← ivar "@claimed") "[]" [← var "block"]).truthy then (do
        pure .nil
      ) else (do
        let _ ← if (← binop .ne (← dispatch call (← ivar "@table") "[]" [← var "block"]) (← constM "RubyFS::FREE")).truthy then (do
            dispatch call (← selfVal) "mark_table" [← var "block", ← constM "RubyFS::FREE"]
          ) else (do
            pure .nil
          )
        ivarSet "@free_blocks" (← binop .add (← ivar "@free_blocks") (← lit 1))
      )
    assign "block" (← binop .add (← var "block") (← lit 1))
  )

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«free_unclaimed_blocks_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«free_unclaimed_blocks».body = RubyFS.«free_unclaimed_blocks» call := by
  simp only [RubyosRubyfs.RubyFS.«free_unclaimed_blocks», RubyFS.«free_unclaimed_blocks», denote_unfold] <;> rfl

/-- `class RubyFS` の `def write_empty_volume()` を翻訳した Lean のコード。 -/
def RubyFS.«write_empty_volume» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "reset_contents" []
  let _ ← dispatch call (← ivar "@block") "fill" [← lit 0]
  let _ ← sendBlock call (← ivar "@data_start") "times" [] (blockM ["block"] ["block"] (do
    dispatch call (← selfVal) "write_block" [← var "block"]
  ))
  let _ ← sendBlock call (← dispatch call (← constM "RubyFS::MAGIC") "bytesize" []) "times" [] (blockM ["index"] ["index"] (do
    dispatch call (← ivar "@block") "[]=" [← var "index", ← dispatch call (← constM "RubyFS::MAGIC") "getbyte" [← var "index"]]
  ))
  let _ ← dispatch call (← selfVal) "put32" [← ivar "@block", ← constM "RubyFS::VERSION_AT", ← constM "RubyFS::VERSION"]
  let _ ← dispatch call (← selfVal) "put32" [← ivar "@block", ← constM "RubyFS::BLOCK_BYTES_AT", ← constM "RubyFS::BLOCK_BYTES"]
  let _ ← dispatch call (← selfVal) "put32" [← ivar "@block", ← constM "RubyFS::TOTAL_BLOCKS_AT", ← ivar "@total_blocks"]
  let _ ← dispatch call (← selfVal) "put32" [← ivar "@block", ← constM "RubyFS::DIRECTORY_START_AT", ← constM "RubyFS::DIRECTORY_START"]
  let _ ← dispatch call (← selfVal) "put32" [← ivar "@block", ← constM "RubyFS::DIRECTORY_BLOCKS_AT", ← constM "RubyFS::DIRECTORY_BLOCKS"]
  let _ ← dispatch call (← selfVal) "put32" [← ivar "@block", ← constM "RubyFS::TABLE_START_AT", ← constM "RubyFS::TABLE_START"]
  let _ ← dispatch call (← selfVal) "put32" [← ivar "@block", ← constM "RubyFS::TABLE_BLOCKS_AT", ← ivar "@table_blocks"]
  let _ ← dispatch call (← selfVal) "put32" [← ivar "@block", ← constM "RubyFS::DATA_START_AT", ← ivar "@data_start"]
  let _ ← dispatch call (← selfVal) "put32" [← ivar "@block", ← constM "RubyFS::SUPERBLOCK_CHECKSUM_AT", ← dispatch call (← selfVal) "block_checksum" [← constM "RubyFS::SUPERBLOCK_CHECKSUM_AT"]]
  let _ ← dispatch call (← selfVal) "write_block" [← lit 0]
  dispatch call (← ivar "@disk") "flush" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«write_empty_volume_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«write_empty_volume».body = RubyFS.«write_empty_volume» call := by
  simp only [RubyosRubyfs.RubyFS.«write_empty_volume», RubyFS.«write_empty_volume», denote_unfold] <;> rfl

/-- `class RubyFS` の `def enter_in_directory()` を翻訳した Lean のコード。 -/
def RubyFS.«enter_in_directory» (call : Callee) : RubyM Value := do
  let _ ← assign "slot" (← dispatch call (← selfVal) "slot_of" [← ivar "@save_name"])
  let _ ← if (← binop .lt (← var "slot") (← lit 0)).truthy then (do
      assign "slot" (← dispatch call (← selfVal) "slot_of" [← strLit ""])
    ) else (do
      pure .nil
    )
  let _ ← assign "old_first" (← dispatch call (← ivar "@firsts") "[]" [← var "slot"])
  let _ ← assign "old_blocks" (← (if (← dispatch call (← dispatch call (← ivar "@names") "[]" [← var "slot"]) "empty?" []).truthy then (do lit 0) else (do call "RubyFS.blocks_for" [← dispatch call (← ivar "@sizes") "[]" [← var "slot"]])))
  let _ ← dispatch call (← selfVal) "write_dirty_table" []
  let _ ← assign "first" (← (if (← dispatch call (← ivar "@save_blocks") "empty?" []).truthy then (do lit 0) else (do dispatch call (← ivar "@save_blocks") "[]" [← lit 0])))
  let _ ← dispatch call (← selfVal) "set_entry" [← var "slot", ← ivar "@save_name", ← dispatch call (← ivar "@save_text") "bytesize" [], ← var "first", ← call "RubyFS.checksum" [← ivar "@save_text"]]
  let _ ← dispatch call (← selfVal) "write_directory_sector" [← var "slot"]
  let _ ← dispatch call (← selfVal) "release" [← var "old_first", ← var "old_blocks"]
  let _ ← dispatch call (← selfVal) "write_dirty_table" []
  let _ ← ivarSet "@save_text" (← strLit "")
  ivarSet "@saving" (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«enter_in_directory_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«enter_in_directory».body = RubyFS.«enter_in_directory» call := by
  simp only [RubyosRubyfs.RubyFS.«enter_in_directory», RubyFS.«enter_in_directory», denote_unfold] <;> rfl

/-- `class RubyFS` の `def allocate(count)` を翻訳した Lean のコード。 -/
def RubyFS.«allocate» (call : Callee) : RubyM Value := do
  let _ ← assign "blocks" (← arrLit [])
  let _ ← assign "block" (← ivar "@next_search")
  let _ ← whileM (do binop .lt (← dispatch call (← var "blocks") "size" []) (← var "count")) (do
    let _ ← if (← binop .ge (← var "block") (← ivar "@total_blocks")).truthy then (do
        assign "block" (← ivar "@data_start")
      ) else (do
        pure .nil
      )
    let _ ← if (← binop .eq (← dispatch call (← ivar "@table") "[]" [← var "block"]) (← constM "RubyFS::FREE")).truthy then (do
        dispatch call (← var "blocks") "<<" [← var "block"]
      ) else (do
        pure .nil
      )
    assign "block" (← binop .add (← var "block") (← lit 1))
  )
  let _ ← ivarSet "@next_search" (← var "block")
  let _ ← sendBlock call (← var "blocks") "each_with_index" [] (blockM ["taken", "index"] ["taken", "index"] (do
    dispatch call (← selfVal) "mark_table" [← var "taken", ← (if (← binop .lt (← binop .add (← var "index") (← lit 1)) (← var "count")).truthy then (do dispatch call (← var "blocks") "[]" [← binop .add (← var "index") (← lit 1)]) else (do constM "RubyFS::END_OF_FILE"))]
  ))
  let _ ← ivarSet "@free_blocks" (← binop .sub (← ivar "@free_blocks") (← var "count"))
  var "blocks"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«allocate_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«allocate».body = RubyFS.«allocate» call := by
  simp only [RubyosRubyfs.RubyFS.«allocate», RubyFS.«allocate», denote_unfold] <;> rfl

/-- `class RubyFS` の `def release(first, count)` を翻訳した Lean のコード。 -/
def RubyFS.«release» (call : Callee) : RubyM Value := do
  let _ ← assign "block" (← var "first")
  let _ ← sendBlock call (← var "count") "times" [] (blockM [] ["following"] (do
    let _ ← assign "following" (← dispatch call (← ivar "@table") "[]" [← var "block"])
    let _ ← dispatch call (← selfVal) "mark_table" [← var "block", ← constM "RubyFS::FREE"]
    assign "block" (← var "following")
  ))
  ivarSet "@free_blocks" (← binop .add (← ivar "@free_blocks") (← var "count"))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«release_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«release».body = RubyFS.«release» call := by
  simp only [RubyosRubyfs.RubyFS.«release», RubyFS.«release», denote_unfold] <;> rfl

/-- `class RubyFS` の `def slot_of(name)` を翻訳した Lean のコード。 -/
def RubyFS.«slot_of» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← constM "RubyFS::MAX_FILES") "times" [] (blockM ["slot"] ["slot"] (do
    if (← binop .eq (← dispatch call (← ivar "@names") "[]" [← var "slot"]) (← var "name")).truthy then
      returnM (← var "slot")
    else
      pure .nil
  ))
  lit (-1)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«slot_of_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«slot_of».body = RubyFS.«slot_of» call := by
  simp only [RubyosRubyfs.RubyFS.«slot_of», RubyFS.«slot_of», denote_unfold] <;> rfl

/-- `class RubyFS` の `def set_entry(slot, name, size, first, checksum)` を翻訳した Lean のコード。 -/
def RubyFS.«set_entry» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← ivar "@names") "[]=" [← var "slot", ← var "name"]
  let _ ← dispatch call (← ivar "@sizes") "[]=" [← var "slot", ← var "size"]
  let _ ← dispatch call (← ivar "@firsts") "[]=" [← var "slot", ← var "first"]
  dispatch call (← ivar "@checksums") "[]=" [← var "slot", ← var "checksum"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«set_entry_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«set_entry».body = RubyFS.«set_entry» call := by
  simp only [RubyosRubyfs.RubyFS.«set_entry», RubyFS.«set_entry», denote_unfold] <;> rfl

/-- `class RubyFS` の `def write_directory_sector(slot)` を翻訳した Lean のコード。 -/
def RubyFS.«write_directory_sector» (call : Callee) : RubyM Value := do
  let _ ← assign "first_slot" (← binop .sub (← var "slot") (← binop .mod (← var "slot") (← constM "RubyFS::ENTRIES_PER_SECTOR")))
  let _ ← dispatch call (← ivar "@sector") "fill" [← lit 0]
  let _ ← sendBlock call (← constM "RubyFS::ENTRIES_PER_SECTOR") "times" [] (blockM ["index"] ["index", "entry", "name"] (do
    let _ ← assign "entry" (← binop .mul (← var "index") (← constM "RubyFS::ENTRY_BYTES"))
    let _ ← assign "name" (← dispatch call (← ivar "@names") "[]" [← binop .add (← var "first_slot") (← var "index")])
    let _ ← sendBlock call (← dispatch call (← var "name") "bytesize" []) "times" [] (blockM ["byte"] ["byte"] (do
      dispatch call (← ivar "@sector") "[]=" [← binop .add (← var "entry") (← var "byte"), ← dispatch call (← var "name") "getbyte" [← var "byte"]]
    ))
    let _ ← dispatch call (← selfVal) "put32" [← ivar "@sector", ← binop .add (← var "entry") (← constM "RubyFS::SIZE_AT"), ← dispatch call (← ivar "@sizes") "[]" [← binop .add (← var "first_slot") (← var "index")]]
    let _ ← dispatch call (← selfVal) "put32" [← ivar "@sector", ← binop .add (← var "entry") (← constM "RubyFS::FIRST_BLOCK_AT"), ← dispatch call (← ivar "@firsts") "[]" [← binop .add (← var "first_slot") (← var "index")]]
    dispatch call (← selfVal) "put32" [← ivar "@sector", ← binop .add (← var "entry") (← constM "RubyFS::CHECKSUM_AT"), ← dispatch call (← ivar "@checksums") "[]" [← binop .add (← var "first_slot") (← var "index")]]
  ))
  dispatch call (← ivar "@disk") "write" [← binop .add (← binop .mul (← constM "RubyFS::DIRECTORY_START") (← constM "RubyFS::SECTORS_PER_BLOCK")) (← binop .div (← var "slot") (← constM "RubyFS::ENTRIES_PER_SECTOR")), ← lit 1, ← ivar "@sector", ← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«write_directory_sector_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«write_directory_sector».body = RubyFS.«write_directory_sector» call := by
  simp only [RubyosRubyfs.RubyFS.«write_directory_sector», RubyFS.«write_directory_sector», denote_unfold] <;> rfl

/-- `class RubyFS` の `def mark_table(block, value)` を翻訳した Lean のコード。 -/
def RubyFS.«mark_table» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← ivar "@table") "[]=" [← var "block", ← var "value"]
  dispatch call (← ivar "@table_dirty") "[]=" [← binop .div (← var "block") (← constM "RubyFS::TABLE_ENTRIES_PER_SECTOR"), (.bool true)]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«mark_table_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«mark_table».body = RubyFS.«mark_table» call := by
  simp only [RubyosRubyfs.RubyFS.«mark_table», RubyFS.«mark_table», denote_unfold] <;> rfl

/-- `class RubyFS` の `def write_dirty_table()` を翻訳した Lean のコード。 -/
def RubyFS.«write_dirty_table» (call : Callee) : RubyM Value := do
  sendBlock call (← ivar "@table_dirty") "each_with_index" [] (blockM ["dirty", "sector"] ["dirty", "sector"] (do
    let _ ← if (← var "dirty").truthy then (do
        pure .nil
      ) else (do
        nextM .nil
      )
    let _ ← dispatch call (← selfVal) "write_table_sector" [← var "sector"]
    dispatch call (← ivar "@table_dirty") "[]=" [← var "sector", (.bool false)]
  ))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«write_dirty_table_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«write_dirty_table».body = RubyFS.«write_dirty_table» call := by
  simp only [RubyosRubyfs.RubyFS.«write_dirty_table», RubyFS.«write_dirty_table», denote_unfold] <;> rfl

/-- `class RubyFS` の `def write_table_sector(sector)` を翻訳した Lean のコード。 -/
def RubyFS.«write_table_sector» (call : Callee) : RubyM Value := do
  let _ ← assign "first" (← binop .mul (← var "sector") (← constM "RubyFS::TABLE_ENTRIES_PER_SECTOR"))
  let _ ← sendBlock call (← constM "RubyFS::TABLE_ENTRIES_PER_SECTOR") "times" [] (blockM ["index"] ["index", "block"] (do
    let _ ← assign "block" (← binop .add (← var "first") (← var "index"))
    dispatch call (← selfVal) "put32" [← ivar "@sector", ← binop .mul (← var "index") (← constM "RubyFS::TABLE_ENTRY_BYTES"), ← (if (← binop .lt (← var "block") (← ivar "@total_blocks")).truthy then (do dispatch call (← ivar "@table") "[]" [← var "block"]) else (do constM "RubyFS::FREE"))]
  ))
  dispatch call (← ivar "@disk") "write" [← binop .add (← binop .mul (← constM "RubyFS::TABLE_START") (← constM "RubyFS::SECTORS_PER_BLOCK")) (← var "sector"), ← lit 1, ← ivar "@sector", ← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«write_table_sector_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«write_table_sector».body = RubyFS.«write_table_sector» call := by
  simp only [RubyosRubyfs.RubyFS.«write_table_sector», RubyFS.«write_table_sector», denote_unfold] <;> rfl

/-- `class RubyFS` の `def read_block(block)` を翻訳した Lean のコード。 -/
def RubyFS.«read_block» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@disk") "read" [← binop .mul (← var "block") (← constM "RubyFS::SECTORS_PER_BLOCK"), ← constM "RubyFS::SECTORS_PER_BLOCK", ← ivar "@block", ← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«read_block_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«read_block».body = RubyFS.«read_block» call := by
  simp only [RubyosRubyfs.RubyFS.«read_block», RubyFS.«read_block», denote_unfold] <;> rfl

/-- `class RubyFS` の `def write_block(block)` を翻訳した Lean のコード。 -/
def RubyFS.«write_block» (call : Callee) : RubyM Value := do
  dispatch call (← ivar "@disk") "write" [← binop .mul (← var "block") (← constM "RubyFS::SECTORS_PER_BLOCK"), ← constM "RubyFS::SECTORS_PER_BLOCK", ← ivar "@block", ← lit 0]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«write_block_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«write_block».body = RubyFS.«write_block» call := by
  simp only [RubyosRubyfs.RubyFS.«write_block», RubyFS.«write_block», denote_unfold] <;> rfl

/-- `class RubyFS` の `def copy_to_text(text, offset, count)` を翻訳した Lean のコード。 -/
def RubyFS.«copy_to_text» (call : Callee) : RubyM Value := do
  let _ ← assign "index" (← lit 0)
  whileM (do binop .lt (← var "index") (← var "count")) (do
    let _ ← dispatch call (← var "text") "[]=" [← binop .add (← var "offset") (← var "index"), ← dispatch call (← dispatch call (← ivar "@block") "[]" [← var "index"]) "%fresh" [← strLit "chr"]]
    assign "index" (← binop .add (← var "index") (← lit 1))
  )

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«copy_to_text_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«copy_to_text».body = RubyFS.«copy_to_text» call := by
  simp only [RubyosRubyfs.RubyFS.«copy_to_text», RubyFS.«copy_to_text», denote_unfold] <;> rfl

/-- `class RubyFS` の `def copy_from_text(text, offset)` を翻訳した Lean のコード。 -/
def RubyFS.«copy_from_text» (call : Callee) : RubyM Value := do
  let _ ← assign "count" (← dispatch call (← arrLit [← binop .sub (← dispatch call (← var "text") "bytesize" []) (← var "offset"), ← constM "RubyFS::BLOCK_BYTES"]) "min" [])
  let _ ← assign "index" (← lit 0)
  let _ ← whileM (do binop .lt (← var "index") (← var "count")) (do
    let _ ← dispatch call (← ivar "@block") "[]=" [← var "index", ← dispatch call (← var "text") "getbyte" [← binop .add (← var "offset") (← var "index")]]
    assign "index" (← binop .add (← var "index") (← lit 1))
  )
  whileM (do binop .lt (← var "index") (← constM "RubyFS::BLOCK_BYTES")) (do
    let _ ← dispatch call (← ivar "@block") "[]=" [← var "index", ← lit 0]
    assign "index" (← binop .add (← var "index") (← lit 1))
  )

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«copy_from_text_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«copy_from_text».body = RubyFS.«copy_from_text» call := by
  simp only [RubyosRubyfs.RubyFS.«copy_from_text», RubyFS.«copy_from_text», denote_unfold] <;> rfl

/-- `class RubyFS` の `def get32(bytes, offset)` を翻訳した Lean のコード。 -/
def RubyFS.«get32» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← dispatch call (← dispatch call (← var "bytes") "[]" [← var "offset"]) "|" [← dispatch call (← dispatch call (← var "bytes") "[]" [← binop .add (← var "offset") (← lit 1)]) "<<" [← lit 8]]) "|" [← dispatch call (← dispatch call (← var "bytes") "[]" [← binop .add (← var "offset") (← lit 2)]) "<<" [← lit 16]]) "|" [← dispatch call (← dispatch call (← var "bytes") "[]" [← binop .add (← var "offset") (← lit 3)]) "<<" [← lit 24]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«get32_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«get32».body = RubyFS.«get32» call := by
  simp only [RubyosRubyfs.RubyFS.«get32», RubyFS.«get32», denote_unfold] <;> rfl

/-- `class RubyFS` の `def put32(bytes, offset, value)` を翻訳した Lean のコード。 -/
def RubyFS.«put32» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "bytes") "[]=" [← var "offset", ← dispatch call (← var "value") "&" [← lit 255]]
  let _ ← dispatch call (← var "bytes") "[]=" [← binop .add (← var "offset") (← lit 1), ← dispatch call (← dispatch call (← var "value") ">>" [← lit 8]) "&" [← lit 255]]
  let _ ← dispatch call (← var "bytes") "[]=" [← binop .add (← var "offset") (← lit 2), ← dispatch call (← dispatch call (← var "value") ">>" [← lit 16]) "&" [← lit 255]]
  dispatch call (← var "bytes") "[]=" [← binop .add (← var "offset") (← lit 3), ← dispatch call (← dispatch call (← var "value") ">>" [← lit 24]) "&" [← lit 255]]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«put32_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«put32».body = RubyFS.«put32» call := by
  simp only [RubyosRubyfs.RubyFS.«put32», RubyFS.«put32», denote_unfold] <;> rfl

/-- `class RubyFS` の `def block_checksum(count)` を翻訳した Lean のコード。 -/
def RubyFS.«block_checksum» (call : Callee) : RubyM Value := do
  let _ ← assign "sum" (← constM "RubyFS::CHECKSUM_SEED")
  let _ ← sendBlock call (← var "count") "times" [] (blockM ["index"] ["index"] (do
    assign "sum" (← dispatch call (← binop .mul (← dispatch call (← var "sum") "^" [← dispatch call (← ivar "@block") "[]" [← var "index"]]) (← constM "RubyFS::CHECKSUM_PRIME")) "&" [← lit 4294967295])
  ))
  var "sum"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«block_checksum_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«block_checksum».body = RubyFS.«block_checksum» call := by
  simp only [RubyosRubyfs.RubyFS.«block_checksum», RubyFS.«block_checksum», denote_unfold] <;> rfl

/-- `class RubyFS` の `def self.checksum(text)` を翻訳した Lean のコード。 -/
def RubyFS.«self.checksum» (call : Callee) : RubyM Value := do
  let _ ← assign "sum" (← constM "RubyFS::CHECKSUM_SEED")
  let _ ← assign "index" (← lit 0)
  let _ ← assign "size" (← dispatch call (← var "text") "bytesize" [])
  let _ ← whileM (do binop .lt (← var "index") (← var "size")) (do
    let _ ← assign "sum" (← dispatch call (← binop .mul (← dispatch call (← var "sum") "^" [← dispatch call (← var "text") "getbyte" [← var "index"]]) (← constM "RubyFS::CHECKSUM_PRIME")) "&" [← lit 4294967295])
    assign "index" (← binop .add (← var "index") (← lit 1))
  )
  var "sum"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«self.checksum_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«self.checksum».body = RubyFS.«self.checksum» call := by
  simp only [RubyosRubyfs.RubyFS.«self.checksum», RubyFS.«self.checksum», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class RubyFS` の `def self.blocks_for(bytes)` を翻訳した Lean のコード。 -/
def RubyFS.«self.blocks_for» (call : Callee) : RubyM Value := do
  binop .div (← binop .sub (← binop .add (← var "bytes") (← constM "RubyFS::BLOCK_BYTES")) (← lit 1)) (← constM "RubyFS::BLOCK_BYTES")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem RubyFS.«self.blocks_for_eq» (call : Callee) : denote call RubyosRubyfs.RubyFS.«self.blocks_for».body = RubyFS.«self.blocks_for» call := by
  simp only [RubyosRubyfs.RubyFS.«self.blocks_for», RubyFS.«self.blocks_for», denote_unfold] <;> rfl

end SpinelSem.FromRuby.RubyosRubyfs.Code
