import IrCode.Text
set_option autoImplicit false

namespace Ir.Code

def wcheck.types : Types where
  keys := #[
    .int false .w64,
    .int false .w32,
    .bool,
    .int false .size,
    .int false .w8,
    .tuple [1, 1]]
  shapes := #[
    none,
    none,
    none,
    none,
    none,
    none]
  lays := #[
    ⟨8, 8, []⟩,
    ⟨4, 4, []⟩,
    ⟨1, 1, []⟩,
    ⟨8, 8, []⟩,
    ⟨1, 1, []⟩,
    ⟨8, 4, [[0, 4]]⟩]

def wcheck.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := wcheck.types
  decls := [
    ]
  strs := #[]
  sites := #[
    site "src/level_bits.stv" 0 8 "level_bits.level_mk_data",
    site "src/level_bits.stv" 0 8 "level_bits.level_data_hash",
    site "src/level_bits.stv" 0 8 "level_bits.level_data_depth",
    site "src/level_bits.stv" 0 8 "level_bits.level_data_has_mvar",
    site "src/level_bits.stv" 0 8 "level_bits.level_data_has_param",
    site "src/expr_bits.stv" 0 8 "expr_bits.expr_mk_app_data",
    site "src/expr_bits.stv" 0 8 "expr_bits.expr_data_hash",
    site "src/expr_bits.stv" 0 8 "expr_bits.expr_data_approx_depth",
    site "src/expr_bits.stv" 0 8 "expr_bits.expr_data_loose_bvar_range",
    site "src/expr_bits.stv" 0 8 "expr_bits.expr_data_has_fvar",
    site "src/expr_bits.stv" 0 8 "expr_bits.expr_data_has_expr_mvar",
    site "src/expr_bits.stv" 0 8 "expr_bits.expr_data_has_level_mvar",
    site "src/expr_bits.stv" 0 8 "expr_bits.expr_data_has_level_param",
    site "src/binder_bits.stv" 0 8 "binder_bits.binder_info_hash",
    site "src/binder_bits.stv" 0 8 "binder_bits.binder_is_explicit",
    site "src/binder_bits.stv" 0 8 "binder_bits.binder_is_implicit",
    site "src/binder_bits.stv" 0 8 "binder_bits.binder_is_strict_implicit",
    site "src/binder_bits.stv" 0 8 "binder_bits.binder_is_inst_implicit",
    site "src/utf8_bits.stv" 0 8 "utf8_bits.rt_get_utf8_size",
    site "src/utf8_bits.stv" 0 8 "utf8_bits.char_utf8_size",
    site "src/utf8_bits.stv" 0 8 "utf8_bits.utf8_verify_2",
    site "src/utf8_bits.stv" 0 8 "utf8_bits.utf8_verify_3",
    site "src/utf8_bits.stv" 0 8 "utf8_bits.utf8_verify_4",
    site "src/utf8_bits.stv" 0 8 "utf8_bits.utf8_assemble_4_unchecked",
    site "src/arena_ast.stv" 0 4 "arena_ast.slot_start",
    site "src/arena_ast.stv" 1 69 "arena_ast.slot_start",
    site "src/bytes_util.stv" 0 4 "bytes_util.hex_lower",
    site "src/bytes_util.stv" 1 35 "bytes_util.hex_lower",
    site "src/bytes_util.stv" 1 51 "bytes_util.hex_lower",
    site "src/bytes_util.stv" 0 8 "bytes_util.lean_mix_hash64",
    site "src/lkernel.stv" 0 4 "lkernel.cache_slot_u32",
    site "src/lkernel.stv" 0 4 "lkernel.cache_slot_pair",
    site "src/lkernel.stv" 0 4 "lkernel.memo_key",
    site "src/lkernel.stv" 0 4 "lkernel.memo_slot",
    site "src/lkernel.stv" 1 28 "lkernel.memo_slot",
    site "src/lkernel.stv" 1 12 "lkernel.memo_slot",
    site "src/lkernel.stv" 0 4 "lkernel.hint_gt",
    site "src/olean_io.stv" 0 4 "olean_io.memo_hash",
    site "src/olean_io.stv" 0 4 "olean_io.is_imm",
    site "src/olean_io.stv" 0 4 "olean_io.imm_val",
    site "src/olean_io.stv" 0 4 "olean_io.is_ident_byte",
    site "src/olean_io.stv" 0 4 "olean_io.is_space_byte",
    site "src/olean_io.stv" 0 4 "olean_io.w_imm",
    site "src/olean_io.stv" 0 4 "olean_io.w_level_data_zero",
    site "src/olean_io.stv" 1 23 "olean_io.w_level_data_zero",
    site "src/sha256.stv" 0 8 "sha256.rotr32",
    site "src/sha256.stv" 0 8 "sha256.choose",
    site "src/sha256.stv" 0 8 "sha256.majority",
    site "src/sha256.stv" 0 8 "sha256.big_sigma0",
    site "src/sha256.stv" 1 12 "sha256.big_sigma0",
    site "src/sha256.stv" 1 30 "sha256.big_sigma0",
    site "src/sha256.stv" 1 49 "sha256.big_sigma0",
    site "src/sha256.stv" 0 8 "sha256.big_sigma1",
    site "src/sha256.stv" 1 12 "sha256.big_sigma1",
    site "src/sha256.stv" 1 30 "sha256.big_sigma1",
    site "src/sha256.stv" 1 49 "sha256.big_sigma1",
    site "src/sha256.stv" 0 8 "sha256.small_sigma0",
    site "src/sha256.stv" 1 12 "sha256.small_sigma0",
    site "src/sha256.stv" 1 30 "sha256.small_sigma0",
    site "src/sha256.stv" 0 8 "sha256.small_sigma1",
    site "src/sha256.stv" 1 12 "sha256.small_sigma1",
    site "src/sha256.stv" 1 31 "sha256.small_sigma1",
    site "src/expr_bits.stv" 0 8 "expr_bits.pack_expr_data",
    site "src/expr_bits.stv" 0 8 "expr_bits.mix_hash32"]
  statics := #[]
  main := none
  init := none
  cell := none

def wcheck.level_bits.level_mk_data : Fn :=
  fn 0 "level_bits.level_mk_data" [0, 1, 1, 1] (some 0) false 0 #[
    ⟨[(0, 0), (1, 1), (2, 1), (3, 1)], #[
      ⟨some 4, .total .and, some 0, [.val 0, .int 4294967295 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .and, some 1, [.val 2, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 6, .cast .exact, some 0, [.val 5], [some 1], none⟩,
      ⟨some 7, .total .shlWrap, some 0, [.val 6, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 8, .total .and, some 1, [.val 3, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 9, .cast .exact, some 0, [.val 8], [some 1], none⟩,
      ⟨some 10, .total .shlWrap, some 0, [.val 9, .int 33 (some 0)], [some 0, some 0], none⟩,
      ⟨some 11, .total .and, some 1, [.val 1, .int 16777215 (some 1)], [some 1, some 1], none⟩,
      ⟨some 12, .cast .exact, some 0, [.val 11], [some 1], none⟩,
      ⟨some 13, .total .shlWrap, some 0, [.val 12, .int 40 (some 0)], [some 0, some 0], none⟩,
      ⟨some 14, .total .or, some 0, [.val 4, .val 7], [some 0, some 0], none⟩,
      ⟨some 15, .total .or, some 0, [.val 14, .val 10], [some 0, some 0], none⟩,
      ⟨some 16, .total .or, some 0, [.val 15, .val 13], [some 0, some 0], none⟩], .ret (some (.val 16))⟩]

def wcheck.level_bits.level_data_hash : Fn :=
  fn 1 "level_bits.level_data_hash" [0] (some 0) false 1 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .cast .wrap, some 1, [.val 0], [some 0], none⟩,
      ⟨some 2, .cast .exact, some 0, [.val 1], [some 1], none⟩], .ret (some (.val 2))⟩]

def wcheck.level_bits.level_data_depth : Fn :=
  fn 2 "level_bits.level_data_depth" [0] (some 0) false 2 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shrWrap, some 0, [.val 0, .int 40 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 1))⟩]

def wcheck.level_bits.level_data_has_mvar : Fn :=
  fn 3 "level_bits.level_data_has_mvar" [0] (some 1) false 3 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shrWrap, some 0, [.val 0, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .and, some 0, [.val 1, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .cast .wrap, some 1, [.val 2], [some 0], none⟩], .ret (some (.val 3))⟩]

def wcheck.level_bits.level_data_has_param : Fn :=
  fn 4 "level_bits.level_data_has_param" [0] (some 1) false 4 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shrWrap, some 0, [.val 0, .int 33 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .and, some 0, [.val 1, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .cast .wrap, some 1, [.val 2], [some 0], none⟩], .ret (some (.val 3))⟩]

def wcheck.expr_bits.expr_mk_app_data : Fn :=
  fn 5 "expr_bits.expr_mk_app_data" [0, 0] (some 0) false 5 #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .cast .wrap, some 1, [.val 0], [some 0], none⟩,
      ⟨some 3, .cast .wrap, some 1, [.val 1], [some 0], none⟩,
      ⟨some 4, .total .mulWrap, some 1, [.val 3, .int 3432918353 (some 1)], [some 1, some 1], none⟩,
      ⟨some 5, .total .shrWrap, some 1, [.val 4, .int 15 (some 1)], [some 1, some 1], none⟩,
      ⟨some 6, .total .xor, some 1, [.val 4, .val 5], [some 1, some 1], none⟩,
      ⟨some 7, .total .mulWrap, some 1, [.val 6, .int 461845907 (some 1)], [some 1, some 1], none⟩,
      ⟨some 8, .total .xor, some 1, [.val 2, .val 7], [some 1, some 1], none⟩,
      ⟨some 9, .total .shrWrap, some 1, [.val 8, .int 19 (some 1)], [some 1, some 1], none⟩,
      ⟨some 10, .total .shlWrap, some 1, [.val 8, .int 13 (some 1)], [some 1, some 1], none⟩,
      ⟨some 11, .total .or, some 1, [.val 9, .val 10], [some 1, some 1], none⟩,
      ⟨some 12, .total .mulWrap, some 1, [.val 11, .int 5 (some 1)], [some 1, some 1], none⟩,
      ⟨some 13, .total .addWrap, some 1, [.val 12, .int 3864292196 (some 1)], [some 1, some 1], none⟩,
      ⟨some 14, .total .or, some 0, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 15, .total .and, some 0, [.val 14, .int 16492674416640 (some 0)], [some 0, some 0], none⟩,
      ⟨some 16, .total .shrWrap, some 0, [.val 0, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 17, .total .and, some 0, [.val 16, .int 255 (some 0)], [some 0, some 0], none⟩,
      ⟨some 18, .cast .wrap, some 1, [.val 17], [some 0], none⟩,
      ⟨some 19, .total .shrWrap, some 0, [.val 1, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 20, .total .and, some 0, [.val 19, .int 255 (some 0)], [some 0, some 0], none⟩,
      ⟨some 21, .cast .wrap, some 1, [.val 20], [some 0], none⟩,
      ⟨some 22, .total .lt, some 2, [.val 18, .val 21], [some 1, some 1], none⟩,
      ⟨some 23, .select, some 1, [.val 22, .val 21, .val 18], [some 2, some 1, some 1], none⟩,
      ⟨some 24, .total .lt, some 2, [.val 23, .int 254 (some 1)], [some 1, some 1], none⟩,
      ⟨some 25, .select, some 1, [.val 24, .val 23, .int 254 (some 1)], [some 2, some 1, some 1], none⟩,
      ⟨some 26, .total .addWrap, some 1, [.val 25, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 27, .total .shrWrap, some 0, [.val 0, .int 44 (some 0)], [some 0, some 0], none⟩,
      ⟨some 28, .total .shrWrap, some 0, [.val 1, .int 44 (some 0)], [some 0, some 0], none⟩,
      ⟨some 29, .total .lt, some 2, [.val 27, .val 28], [some 0, some 0], none⟩,
      ⟨some 30, .select, some 0, [.val 29, .val 28, .val 27], [some 2, some 0, some 0], none⟩,
      ⟨some 31, .cast .exact, some 0, [.val 13], [some 1], none⟩,
      ⟨some 32, .total .or, some 0, [.val 31, .val 15], [some 0, some 0], none⟩,
      ⟨some 33, .cast .exact, some 0, [.val 26], [some 1], none⟩,
      ⟨some 34, .total .shlWrap, some 0, [.val 33, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 35, .total .addWrap, some 0, [.val 32, .val 34], [some 0, some 0], none⟩,
      ⟨some 36, .total .shlWrap, some 0, [.val 30, .int 44 (some 0)], [some 0, some 0], none⟩,
      ⟨some 37, .total .addWrap, some 0, [.val 35, .val 36], [some 0, some 0], none⟩], .ret (some (.val 37))⟩]

def wcheck.expr_bits.expr_data_hash : Fn :=
  fn 6 "expr_bits.expr_data_hash" [0] (some 0) false 6 #[
    ⟨[(0, 0)], #[], .ret (some (.val 0))⟩]

def wcheck.expr_bits.expr_data_approx_depth : Fn :=
  fn 7 "expr_bits.expr_data_approx_depth" [0] (some 1) false 7 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shrWrap, some 0, [.val 0, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .and, some 0, [.val 1, .int 255 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .cast .wrap, some 1, [.val 2], [some 0], none⟩], .ret (some (.val 3))⟩]

def wcheck.expr_bits.expr_data_loose_bvar_range : Fn :=
  fn 8 "expr_bits.expr_data_loose_bvar_range" [0] (some 1) false 8 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shrWrap, some 0, [.val 0, .int 44 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .cast .wrap, some 1, [.val 1], [some 0], none⟩], .ret (some (.val 2))⟩]

def wcheck.expr_bits.expr_data_has_fvar : Fn :=
  fn 9 "expr_bits.expr_data_has_fvar" [0] (some 1) false 9 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shrWrap, some 0, [.val 0, .int 40 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .and, some 0, [.val 1, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .cast .wrap, some 1, [.val 2], [some 0], none⟩], .ret (some (.val 3))⟩]

def wcheck.expr_bits.expr_data_has_expr_mvar : Fn :=
  fn 10 "expr_bits.expr_data_has_expr_mvar" [0] (some 1) false 10 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shrWrap, some 0, [.val 0, .int 41 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .and, some 0, [.val 1, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .cast .wrap, some 1, [.val 2], [some 0], none⟩], .ret (some (.val 3))⟩]

def wcheck.expr_bits.expr_data_has_level_mvar : Fn :=
  fn 11 "expr_bits.expr_data_has_level_mvar" [0] (some 1) false 11 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shrWrap, some 0, [.val 0, .int 42 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .and, some 0, [.val 1, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .cast .wrap, some 1, [.val 2], [some 0], none⟩], .ret (some (.val 3))⟩]

def wcheck.expr_bits.expr_data_has_level_param : Fn :=
  fn 12 "expr_bits.expr_data_has_level_param" [0] (some 1) false 12 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shrWrap, some 0, [.val 0, .int 43 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .and, some 0, [.val 1, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .cast .wrap, some 1, [.val 2], [some 0], none⟩], .ret (some (.val 3))⟩]

def wcheck.binder_bits.binder_info_hash : Fn :=
  fn 13 "binder_bits.binder_info_hash" [1] (some 0) false 13 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .and, some 1, [.val 0, .int 255 (some 1)], [some 1, some 1], none⟩,
      ⟨some 2, .total .eq, some 2, [.val 1, .int 0 (some 1)], [some 1, some 1], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 947 (some 0)))⟩,
    ⟨[], #[
      ⟨some 3, .total .eq, some 2, [.val 1, .int 1 (some 1)], [some 1, some 1], none⟩], .cbr (.val 3) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 1019 (some 0)))⟩,
    ⟨[], #[
      ⟨some 4, .total .eq, some 2, [.val 1, .int 2 (some 1)], [some 1, some 1], none⟩], .cbr (.val 4) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[], .ret (some (.int 1087 (some 0)))⟩,
    ⟨[], #[], .ret (some (.int 1153 (some 0)))⟩]

def wcheck.binder_bits.binder_is_explicit : Fn :=
  fn 14 "binder_bits.binder_is_explicit" [1] (some 1) false 14 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .and, some 1, [.val 0, .int 255 (some 1)], [some 1, some 1], none⟩,
      ⟨some 2, .total .eq, some 2, [.val 1, .int 1 (some 1)], [some 1, some 1], none⟩], .cbr (.val 2) ⟨6, [.int 1 (some 2)]⟩ ⟨5, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[], .ret (some (.int 1 (some 1)))⟩,
    ⟨[], #[
      ⟨some 3, .total .eq, some 2, [.val 1, .int 3 (some 1)], [some 1, some 1], none⟩], .br ⟨4, [.val 3]⟩⟩,
    ⟨[(4, 2)], #[], .cbr (.val 4) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 5, .total .eq, some 2, [.val 1, .int 2 (some 1)], [some 1, some 1], none⟩], .br ⟨6, [.val 5]⟩⟩,
    ⟨[(6, 2)], #[], .cbr (.val 6) ⟨4, [.int 1 (some 2)]⟩ ⟨3, []⟩⟩]

def wcheck.binder_bits.binder_is_implicit : Fn :=
  fn 15 "binder_bits.binder_is_implicit" [1] (some 1) false 15 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .and, some 1, [.val 0, .int 255 (some 1)], [some 1, some 1], none⟩,
      ⟨some 2, .total .eq, some 2, [.val 1, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 3, .select, some 1, [.val 2, .int 1 (some 1), .int 0 (some 1)], [some 2, some 1, some 1], none⟩], .ret (some (.val 3))⟩]

def wcheck.binder_bits.binder_is_strict_implicit : Fn :=
  fn 16 "binder_bits.binder_is_strict_implicit" [1] (some 1) false 16 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .and, some 1, [.val 0, .int 255 (some 1)], [some 1, some 1], none⟩,
      ⟨some 2, .total .eq, some 2, [.val 1, .int 2 (some 1)], [some 1, some 1], none⟩,
      ⟨some 3, .select, some 1, [.val 2, .int 1 (some 1), .int 0 (some 1)], [some 2, some 1, some 1], none⟩], .ret (some (.val 3))⟩]

def wcheck.binder_bits.binder_is_inst_implicit : Fn :=
  fn 17 "binder_bits.binder_is_inst_implicit" [1] (some 1) false 17 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .and, some 1, [.val 0, .int 255 (some 1)], [some 1, some 1], none⟩,
      ⟨some 2, .total .eq, some 2, [.val 1, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 3, .select, some 1, [.val 2, .int 1 (some 1), .int 0 (some 1)], [some 2, some 1, some 1], none⟩], .ret (some (.val 3))⟩]

def wcheck.utf8_bits.rt_get_utf8_size : Fn :=
  fn 18 "utf8_bits.rt_get_utf8_size" [1] (some 1) false 18 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .and, some 1, [.val 0, .int 128 (some 1)], [some 1, some 1], none⟩,
      ⟨some 2, .total .eq, some 2, [.val 1, .int 0 (some 1)], [some 1, some 1], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 1 (some 1)))⟩,
    ⟨[], #[
      ⟨some 3, .total .and, some 1, [.val 0, .int 224 (some 1)], [some 1, some 1], none⟩,
      ⟨some 4, .total .eq, some 2, [.val 3, .int 192 (some 1)], [some 1, some 1], none⟩], .cbr (.val 4) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 2 (some 1)))⟩,
    ⟨[], #[
      ⟨some 5, .total .and, some 1, [.val 0, .int 240 (some 1)], [some 1, some 1], none⟩,
      ⟨some 6, .total .eq, some 2, [.val 5, .int 224 (some 1)], [some 1, some 1], none⟩], .cbr (.val 6) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[], .ret (some (.int 3 (some 1)))⟩,
    ⟨[], #[
      ⟨some 7, .total .and, some 1, [.val 0, .int 248 (some 1)], [some 1, some 1], none⟩,
      ⟨some 8, .total .eq, some 2, [.val 7, .int 240 (some 1)], [some 1, some 1], none⟩], .cbr (.val 8) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[], .ret (some (.int 4 (some 1)))⟩,
    ⟨[], #[
      ⟨some 9, .total .and, some 1, [.val 0, .int 252 (some 1)], [some 1, some 1], none⟩,
      ⟨some 10, .total .eq, some 2, [.val 9, .int 248 (some 1)], [some 1, some 1], none⟩], .cbr (.val 10) ⟨9, []⟩ ⟨10, []⟩⟩,
    ⟨[], #[], .ret (some (.int 5 (some 1)))⟩,
    ⟨[], #[
      ⟨some 11, .total .and, some 1, [.val 0, .int 254 (some 1)], [some 1, some 1], none⟩,
      ⟨some 12, .total .eq, some 2, [.val 11, .int 252 (some 1)], [some 1, some 1], none⟩], .cbr (.val 12) ⟨11, []⟩ ⟨12, []⟩⟩,
    ⟨[], #[], .ret (some (.int 6 (some 1)))⟩,
    ⟨[], #[], .ret (some (.int 1 (some 1)))⟩]

def wcheck.utf8_bits.char_utf8_size : Fn :=
  fn 19 "utf8_bits.char_utf8_size" [1] (some 1) false 19 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .lt, some 2, [.val 0, .int 128 (some 1)], [some 1, some 1], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 3 (some 1)))⟩,
    ⟨[], #[
      ⟨some 2, .total .lt, some 2, [.val 0, .int 2048 (some 1)], [some 1, some 1], none⟩], .cbr (.val 2) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 5 (some 1)))⟩,
    ⟨[], #[
      ⟨some 3, .total .lt, some 2, [.val 0, .int 65536 (some 1)], [some 1, some 1], none⟩], .cbr (.val 3) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[], .ret (some (.int 7 (some 1)))⟩,
    ⟨[], #[], .ret (some (.int 9 (some 1)))⟩]

def wcheck.utf8_bits.utf8_verify_2 : Fn :=
  fn 20 "utf8_bits.utf8_verify_2" [1, 1] (some 1) false 20 #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .total .and, some 1, [.val 0, .int 30 (some 1)], [some 1, some 1], none⟩,
      ⟨some 3, .total .eq, some 2, [.val 2, .int 0 (some 1)], [some 1, some 1], none⟩], .cbr (.val 3) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[
      ⟨some 4, .total .and, some 1, [.val 1, .int 192 (some 1)], [some 1, some 1], none⟩,
      ⟨some 5, .total .eq, some 2, [.val 4, .int 128 (some 1)], [some 1, some 1], none⟩], .cbr (.val 5) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 1 (some 1)))⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩]

def wcheck.utf8_bits.utf8_verify_3 : Fn :=
  fn 21 "utf8_bits.utf8_verify_3" [1, 1, 1] (some 1) false 21 #[
    ⟨[(0, 1), (1, 1), (2, 1)], #[
      ⟨some 3, .total .and, some 1, [.val 1, .int 192 (some 1)], [some 1, some 1], none⟩,
      ⟨some 4, .total .ne, some 2, [.val 3, .int 128 (some 1)], [some 1, some 1], none⟩], .cbr (.val 4) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[
      ⟨some 5, .total .and, some 1, [.val 2, .int 192 (some 1)], [some 1, some 1], none⟩,
      ⟨some 6, .total .ne, some 2, [.val 5, .int 128 (some 1)], [some 1, some 1], none⟩], .cbr (.val 6) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[
      ⟨some 7, .total .and, some 1, [.val 0, .int 15 (some 1)], [some 1, some 1], none⟩,
      ⟨some 8, .total .shlWrap, some 1, [.val 7, .int 12 (some 1)], [some 1, some 1], none⟩,
      ⟨some 9, .total .and, some 1, [.val 1, .int 63 (some 1)], [some 1, some 1], none⟩,
      ⟨some 10, .total .shlWrap, some 1, [.val 9, .int 6 (some 1)], [some 1, some 1], none⟩,
      ⟨some 11, .total .or, some 1, [.val 8, .val 10], [some 1, some 1], none⟩,
      ⟨some 12, .total .lt, some 2, [.val 11, .int 2048 (some 1)], [some 1, some 1], none⟩], .cbr (.val 12) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[
      ⟨some 13, .total .lt, some 2, [.val 11, .int 55296 (some 1)], [some 1, some 1], none⟩], .cbr (.val 13) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[], .ret (some (.int 1 (some 1)))⟩,
    ⟨[], #[
      ⟨some 14, .total .gt, some 2, [.val 11, .int 57343 (some 1)], [some 1, some 1], none⟩], .cbr (.val 14) ⟨9, []⟩ ⟨10, []⟩⟩,
    ⟨[], #[], .ret (some (.int 1 (some 1)))⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩]

def wcheck.utf8_bits.utf8_verify_4 : Fn :=
  fn 22 "utf8_bits.utf8_verify_4" [1, 1, 1, 1] (some 1) false 22 #[
    ⟨[(0, 1), (1, 1), (2, 1), (3, 1)], #[
      ⟨some 4, .total .and, some 1, [.val 1, .int 192 (some 1)], [some 1, some 1], none⟩,
      ⟨some 5, .total .ne, some 2, [.val 4, .int 128 (some 1)], [some 1, some 1], none⟩], .cbr (.val 5) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[
      ⟨some 6, .total .and, some 1, [.val 2, .int 192 (some 1)], [some 1, some 1], none⟩,
      ⟨some 7, .total .ne, some 2, [.val 6, .int 128 (some 1)], [some 1, some 1], none⟩], .cbr (.val 7) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[
      ⟨some 8, .total .and, some 1, [.val 3, .int 192 (some 1)], [some 1, some 1], none⟩,
      ⟨some 9, .total .ne, some 2, [.val 8, .int 128 (some 1)], [some 1, some 1], none⟩], .cbr (.val 9) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[
      ⟨some 10, .total .and, some 1, [.val 0, .int 7 (some 1)], [some 1, some 1], none⟩,
      ⟨some 11, .total .shlWrap, some 1, [.val 10, .int 18 (some 1)], [some 1, some 1], none⟩,
      ⟨some 12, .total .and, some 1, [.val 1, .int 63 (some 1)], [some 1, some 1], none⟩,
      ⟨some 13, .total .shlWrap, some 1, [.val 12, .int 12 (some 1)], [some 1, some 1], none⟩,
      ⟨some 14, .total .or, some 1, [.val 11, .val 13], [some 1, some 1], none⟩,
      ⟨some 15, .total .lt, some 2, [.val 14, .int 65536 (some 1)], [some 1, some 1], none⟩], .cbr (.val 15) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[
      ⟨some 16, .total .lt, some 2, [.val 14, .int 1114112 (some 1)], [some 1, some 1], none⟩], .cbr (.val 16) ⟨9, []⟩ ⟨10, []⟩⟩,
    ⟨[], #[], .ret (some (.int 1 (some 1)))⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩]

def wcheck.utf8_bits.utf8_assemble_4_unchecked : Fn :=
  fn 23 "utf8_bits.utf8_assemble_4_unchecked" [1, 1, 1, 1] (some 1) false 23 #[
    ⟨[(0, 1), (1, 1), (2, 1), (3, 1)], #[
      ⟨some 4, .total .and, some 1, [.val 0, .int 7 (some 1)], [some 1, some 1], none⟩,
      ⟨some 5, .total .shlWrap, some 1, [.val 4, .int 18 (some 1)], [some 1, some 1], none⟩,
      ⟨some 6, .total .and, some 1, [.val 1, .int 63 (some 1)], [some 1, some 1], none⟩,
      ⟨some 7, .total .shlWrap, some 1, [.val 6, .int 12 (some 1)], [some 1, some 1], none⟩,
      ⟨some 8, .total .or, some 1, [.val 5, .val 7], [some 1, some 1], none⟩,
      ⟨some 9, .total .and, some 1, [.val 2, .int 63 (some 1)], [some 1, some 1], none⟩,
      ⟨some 10, .total .shlWrap, some 1, [.val 9, .int 6 (some 1)], [some 1, some 1], none⟩,
      ⟨some 11, .total .or, some 1, [.val 8, .val 10], [some 1, some 1], none⟩,
      ⟨some 12, .total .and, some 1, [.val 3, .int 63 (some 1)], [some 1, some 1], none⟩,
      ⟨some 13, .total .or, some 1, [.val 11, .val 12], [some 1, some 1], none⟩], .ret (some (.val 13))⟩]

def wcheck.arena_ast.slot_start : Fn :=
  fn 24 "arena_ast.slot_start" [1, 3] (some 3) false 24 #[
    ⟨[(0, 1), (1, 3)], #[
      ⟨some 2, .total .shrWrap, some 1, [.val 0, .int 16 (some 1)], [some 1, some 1], none⟩,
      ⟨some 3, .total .xor, some 1, [.val 0, .val 2], [some 1, some 1], none⟩,
      ⟨some 4, .total .mulWrap, some 1, [.val 3, .int 2654435761 (some 1)], [some 1, some 1], none⟩,
      ⟨some 5, .cast .exact, some 3, [.val 4], [some 1], none⟩,
      ⟨some 6, .arith .sub, some 3, [.val 1, .int 1 (some 3)], [some 3, some 3], some 25⟩,
      ⟨some 7, .total .and, some 3, [.val 5, .val 6], [some 3, some 3], none⟩], .ret (some (.val 7))⟩]

def wcheck.bytes_util.hex_lower : Fn :=
  fn 25 "bytes_util.hex_lower" [4] (some 4) false 26 #[
    ⟨[(0, 4)], #[
      ⟨some 1, .total .lt, some 2, [.val 0, .int 10 (some 4)], [some 4, some 4], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 2, .arith .add, some 4, [.int 48 (some 4), .val 0], [some 4, some 4], some 27⟩], .br ⟨3, [.val 2]⟩⟩,
    ⟨[], #[
      ⟨some 3, .arith .add, some 4, [.int 87 (some 4), .val 0], [some 4, some 4], some 28⟩], .br ⟨3, [.val 3]⟩⟩,
    ⟨[(4, 4)], #[], .ret (some (.val 4))⟩]

def wcheck.bytes_util.lean_mix_hash64 : Fn :=
  fn 26 "bytes_util.lean_mix_hash64" [0, 0] (some 0) false 29 #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .total .mulWrap, some 0, [.val 1, .int 14313749767032793493 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .total .shrWrap, some 0, [.val 2, .int 47 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .total .xor, some 0, [.val 2, .val 3], [some 0, some 0], none⟩,
      ⟨some 5, .total .xor, some 0, [.val 4, .int 14313749767032793493 (some 0)], [some 0, some 0], none⟩,
      ⟨some 6, .total .xor, some 0, [.val 0, .val 5], [some 0, some 0], none⟩,
      ⟨some 7, .total .mulWrap, some 0, [.val 6, .int 14313749767032793493 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 7))⟩]

def wcheck.lkernel.cache_slot_u32 : Fn :=
  fn 27 "lkernel.cache_slot_u32" [1] (some 3) false 30 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .mulWrap, some 1, [.val 0, .int 2654435761 (some 1)], [some 1, some 1], none⟩,
      ⟨some 2, .cast .exact, some 3, [.val 1], [some 1], none⟩,
      ⟨some 3, .total .and, some 3, [.val 2, .int 65535 (some 3)], [some 3, some 3], none⟩], .ret (some (.val 3))⟩]

def wcheck.lkernel.cache_slot_pair : Fn :=
  fn 28 "lkernel.cache_slot_pair" [0] (some 3) false 31 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .mulWrap, some 0, [.val 0, .int 11400714819323198485 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .shrWrap, some 0, [.val 1, .int 48 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .cast .wrap, some 3, [.val 2], [some 0], none⟩,
      ⟨some 4, .total .and, some 3, [.val 3, .int 65535 (some 3)], [some 3, some 3], none⟩], .ret (some (.val 4))⟩]

def wcheck.lkernel.memo_key : Fn :=
  fn 29 "lkernel.memo_key" [1, 1] (some 0) false 32 #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .cast .exact, some 0, [.val 0], [some 1], none⟩,
      ⟨some 3, .total .shlWrap, some 0, [.val 2, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .cast .exact, some 0, [.val 1], [some 1], none⟩,
      ⟨some 5, .total .or, some 0, [.val 3, .val 4], [some 0, some 0], none⟩], .ret (some (.val 5))⟩]

def wcheck.lkernel.memo_slot : Fn :=
  fn 30 "lkernel.memo_slot" [1, 1] (some 3) false 33 #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .call 29, some 0, [.val 0, .val 1], [some 1, some 1], some 34⟩,
      ⟨some 3, .call 28, some 3, [.val 2], [some 0], some 35⟩], .ret (some (.val 3))⟩]

def wcheck.lkernel.hint_gt : Fn :=
  fn 31 "lkernel.hint_gt" [5, 5] (some 2) false 36 #[
    ⟨[(0, 5), (1, 5)], #[
      ⟨some 2, .get, some 1, [.val 0, .int 0 (some 3)], [some 5, some 3], none⟩,
      ⟨some 3, .total .eq, some 2, [.val 2, .int 1 (some 1)], [some 1, some 1], none⟩], .cbr (.val 3) ⟨3, []⟩ ⟨4, [.int 0 (some 2)]⟩⟩,
    ⟨[], #[], .ret (some (.int 1 (some 2)))⟩,
    ⟨[], #[
      ⟨some 4, .get, some 1, [.val 0, .int 0 (some 3)], [some 5, some 3], none⟩,
      ⟨some 5, .total .ne, some 2, [.val 4, .int 1 (some 1)], [some 1, some 1], none⟩], .cbr (.val 5) ⟨7, []⟩ ⟨8, [.int 0 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 6, .get, some 1, [.val 1, .int 0 (some 3)], [some 5, some 3], none⟩,
      ⟨some 7, .total .ne, some 2, [.val 6, .int 1 (some 1)], [some 1, some 1], none⟩], .br ⟨4, [.val 7]⟩⟩,
    ⟨[(8, 2)], #[], .cbr (.val 8) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 2)))⟩,
    ⟨[], #[
      ⟨some 9, .get, some 1, [.val 0, .int 0 (some 3)], [some 5, some 3], none⟩,
      ⟨some 10, .total .eq, some 2, [.val 9, .int 2 (some 1)], [some 1, some 1], none⟩], .cbr (.val 10) ⟨11, []⟩ ⟨12, [.int 0 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 11, .get, some 1, [.val 1, .int 0 (some 3)], [some 5, some 3], none⟩,
      ⟨some 12, .total .eq, some 2, [.val 11, .int 1 (some 1)], [some 1, some 1], none⟩], .br ⟨8, [.val 12]⟩⟩,
    ⟨[(13, 2)], #[], .cbr (.val 13) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[
      ⟨some 14, .get, some 1, [.val 0, .int 1 (some 3)], [some 5, some 3], none⟩,
      ⟨some 15, .get, some 1, [.val 1, .int 1 (some 3)], [some 5, some 3], none⟩,
      ⟨some 16, .total .gt, some 2, [.val 14, .val 15], [some 1, some 1], none⟩], .ret (some (.val 16))⟩,
    ⟨[], #[
      ⟨some 17, .get, some 1, [.val 0, .int 0 (some 3)], [some 5, some 3], none⟩,
      ⟨some 18, .total .eq, some 2, [.val 17, .int 2 (some 1)], [some 1, some 1], none⟩], .cbr (.val 18) ⟨15, []⟩ ⟨16, [.int 0 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 19, .get, some 1, [.val 1, .int 0 (some 3)], [some 5, some 3], none⟩,
      ⟨some 20, .total .eq, some 2, [.val 19, .int 2 (some 1)], [some 1, some 1], none⟩], .br ⟨12, [.val 20]⟩⟩,
    ⟨[(21, 2)], #[], .cbr (.val 21) ⟨9, []⟩ ⟨10, []⟩⟩,
    ⟨[], #[], .ret (some (.int 1 (some 2)))⟩,
    ⟨[], #[], .ret (some (.int 0 (some 2)))⟩,
    ⟨[], #[
      ⟨some 22, .get, some 1, [.val 1, .int 0 (some 3)], [some 5, some 3], none⟩,
      ⟨some 23, .total .eq, some 2, [.val 22, .int 0 (some 1)], [some 1, some 1], none⟩], .br ⟨16, [.val 23]⟩⟩,
    ⟨[(24, 2)], #[], .cbr (.val 24) ⟨13, []⟩ ⟨14, []⟩⟩]

def wcheck.olean_io.memo_hash : Fn :=
  fn 32 "olean_io.memo_hash" [3] (some 3) false 37 #[
    ⟨[(0, 3)], #[
      ⟨some 1, .cast .wrap, some 0, [.val 0], [some 3], none⟩,
      ⟨some 2, .total .mulWrap, some 0, [.val 1, .int 11400714819323198485 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .total .shrWrap, some 0, [.val 2, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .total .xor, some 0, [.val 2, .val 3], [some 0, some 0], none⟩,
      ⟨some 5, .cast .wrap, some 3, [.val 4], [some 0], none⟩], .ret (some (.val 5))⟩]

def wcheck.olean_io.is_imm : Fn :=
  fn 33 "olean_io.is_imm" [0] (some 2) false 38 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .and, some 0, [.val 0, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .eq, some 2, [.val 1, .int 1 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 2))⟩]

def wcheck.olean_io.imm_val : Fn :=
  fn 34 "olean_io.imm_val" [0] (some 0) false 39 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shrWrap, some 0, [.val 0, .int 1 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 1))⟩]

def wcheck.olean_io.is_ident_byte : Fn :=
  fn 35 "olean_io.is_ident_byte" [4] (some 2) false 40 #[
    ⟨[(0, 4)], #[
      ⟨some 1, .total .ge, some 2, [.val 0, .int 65 (some 4)], [some 4, some 4], none⟩], .cbr (.val 1) ⟨11, []⟩ ⟨12, [.int 0 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 2, .total .eq, some 2, [.val 0, .int 46 (some 4)], [some 4, some 4], none⟩], .br ⟨2, [.val 2]⟩⟩,
    ⟨[(3, 2)], #[], .ret (some (.val 3))⟩,
    ⟨[], #[
      ⟨some 4, .total .eq, some 2, [.val 0, .int 39 (some 4)], [some 4, some 4], none⟩], .br ⟨4, [.val 4]⟩⟩,
    ⟨[(5, 2)], #[], .cbr (.val 5) ⟨2, [.int 1 (some 2)]⟩ ⟨1, []⟩⟩,
    ⟨[], #[
      ⟨some 6, .total .eq, some 2, [.val 0, .int 95 (some 4)], [some 4, some 4], none⟩], .br ⟨6, [.val 6]⟩⟩,
    ⟨[(7, 2)], #[], .cbr (.val 7) ⟨4, [.int 1 (some 2)]⟩ ⟨3, []⟩⟩,
    ⟨[], #[
      ⟨some 8, .total .ge, some 2, [.val 0, .int 48 (some 4)], [some 4, some 4], none⟩], .cbr (.val 8) ⟨15, []⟩ ⟨16, [.int 0 (some 2)]⟩⟩,
    ⟨[(9, 2)], #[], .cbr (.val 9) ⟨6, [.int 1 (some 2)]⟩ ⟨5, []⟩⟩,
    ⟨[], #[
      ⟨some 10, .total .ge, some 2, [.val 0, .int 97 (some 4)], [some 4, some 4], none⟩], .cbr (.val 10) ⟨13, []⟩ ⟨14, [.int 0 (some 2)]⟩⟩,
    ⟨[(11, 2)], #[], .cbr (.val 11) ⟨8, [.int 1 (some 2)]⟩ ⟨7, []⟩⟩,
    ⟨[], #[
      ⟨some 12, .total .le, some 2, [.val 0, .int 90 (some 4)], [some 4, some 4], none⟩], .br ⟨12, [.val 12]⟩⟩,
    ⟨[(13, 2)], #[], .cbr (.val 13) ⟨10, [.int 1 (some 2)]⟩ ⟨9, []⟩⟩,
    ⟨[], #[
      ⟨some 14, .total .le, some 2, [.val 0, .int 122 (some 4)], [some 4, some 4], none⟩], .br ⟨14, [.val 14]⟩⟩,
    ⟨[(15, 2)], #[], .br ⟨10, [.val 15]⟩⟩,
    ⟨[], #[
      ⟨some 16, .total .le, some 2, [.val 0, .int 57 (some 4)], [some 4, some 4], none⟩], .br ⟨16, [.val 16]⟩⟩,
    ⟨[(17, 2)], #[], .br ⟨8, [.val 17]⟩⟩]

def wcheck.olean_io.is_space_byte : Fn :=
  fn 36 "olean_io.is_space_byte" [4] (some 2) false 41 #[
    ⟨[(0, 4)], #[
      ⟨some 1, .total .eq, some 2, [.val 0, .int 32 (some 4)], [some 4, some 4], none⟩], .cbr (.val 1) ⟨4, [.int 1 (some 2)]⟩ ⟨3, []⟩⟩,
    ⟨[], #[
      ⟨some 2, .total .eq, some 2, [.val 0, .int 13 (some 4)], [some 4, some 4], none⟩], .br ⟨2, [.val 2]⟩⟩,
    ⟨[(3, 2)], #[], .ret (some (.val 3))⟩,
    ⟨[], #[
      ⟨some 4, .total .eq, some 2, [.val 0, .int 9 (some 4)], [some 4, some 4], none⟩], .br ⟨4, [.val 4]⟩⟩,
    ⟨[(5, 2)], #[], .cbr (.val 5) ⟨2, [.int 1 (some 2)]⟩ ⟨1, []⟩⟩]

def wcheck.olean_io.w_imm : Fn :=
  fn 37 "olean_io.w_imm" [0] (some 0) false 42 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shlWrap, some 0, [.val 0, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .or, some 0, [.val 1, .int 1 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 2))⟩]

def wcheck.olean_io.w_level_data_zero : Fn :=
  fn 38 "olean_io.w_level_data_zero" [] (some 0) false 43 #[
    ⟨[], #[
      ⟨some 0, .call 0, some 0, [.int 2221 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1)], [some 0, some 1, some 1, some 1], some 44⟩], .ret (some (.val 0))⟩]

def wcheck.sha256.rotr32 : Fn :=
  fn 39 "sha256.rotr32" [1, 1] (some 1) false 45 #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .total .shrWrap, some 1, [.val 0, .val 1], [some 1, some 1], none⟩,
      ⟨some 3, .total .subWrap, some 1, [.int 32 (some 1), .val 1], [some 1, some 1], none⟩,
      ⟨some 4, .total .shlWrap, some 1, [.val 0, .val 3], [some 1, some 1], none⟩,
      ⟨some 5, .total .or, some 1, [.val 2, .val 4], [some 1, some 1], none⟩], .ret (some (.val 5))⟩]

def wcheck.sha256.choose : Fn :=
  fn 40 "sha256.choose" [1, 1, 1] (some 1) false 46 #[
    ⟨[(0, 1), (1, 1), (2, 1)], #[
      ⟨some 3, .total .and, some 1, [.val 0, .val 1], [some 1, some 1], none⟩,
      ⟨some 4, .total .not, some 1, [.val 0], [some 1], none⟩,
      ⟨some 5, .total .and, some 1, [.val 4, .val 2], [some 1, some 1], none⟩,
      ⟨some 6, .total .xor, some 1, [.val 3, .val 5], [some 1, some 1], none⟩], .ret (some (.val 6))⟩]

def wcheck.sha256.majority : Fn :=
  fn 41 "sha256.majority" [1, 1, 1] (some 1) false 47 #[
    ⟨[(0, 1), (1, 1), (2, 1)], #[
      ⟨some 3, .total .and, some 1, [.val 0, .val 1], [some 1, some 1], none⟩,
      ⟨some 4, .total .and, some 1, [.val 0, .val 2], [some 1, some 1], none⟩,
      ⟨some 5, .total .xor, some 1, [.val 3, .val 4], [some 1, some 1], none⟩,
      ⟨some 6, .total .and, some 1, [.val 1, .val 2], [some 1, some 1], none⟩,
      ⟨some 7, .total .xor, some 1, [.val 5, .val 6], [some 1, some 1], none⟩], .ret (some (.val 7))⟩]

def wcheck.sha256.big_sigma0 : Fn :=
  fn 42 "sha256.big_sigma0" [1] (some 1) false 48 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .call 39, some 1, [.val 0, .int 2 (some 1)], [some 1, some 1], some 49⟩,
      ⟨some 2, .call 39, some 1, [.val 0, .int 13 (some 1)], [some 1, some 1], some 50⟩,
      ⟨some 3, .total .xor, some 1, [.val 1, .val 2], [some 1, some 1], none⟩,
      ⟨some 4, .call 39, some 1, [.val 0, .int 22 (some 1)], [some 1, some 1], some 51⟩,
      ⟨some 5, .total .xor, some 1, [.val 3, .val 4], [some 1, some 1], none⟩], .ret (some (.val 5))⟩]

def wcheck.sha256.big_sigma1 : Fn :=
  fn 43 "sha256.big_sigma1" [1] (some 1) false 52 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .call 39, some 1, [.val 0, .int 6 (some 1)], [some 1, some 1], some 53⟩,
      ⟨some 2, .call 39, some 1, [.val 0, .int 11 (some 1)], [some 1, some 1], some 54⟩,
      ⟨some 3, .total .xor, some 1, [.val 1, .val 2], [some 1, some 1], none⟩,
      ⟨some 4, .call 39, some 1, [.val 0, .int 25 (some 1)], [some 1, some 1], some 55⟩,
      ⟨some 5, .total .xor, some 1, [.val 3, .val 4], [some 1, some 1], none⟩], .ret (some (.val 5))⟩]

def wcheck.sha256.small_sigma0 : Fn :=
  fn 44 "sha256.small_sigma0" [1] (some 1) false 56 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .call 39, some 1, [.val 0, .int 7 (some 1)], [some 1, some 1], some 57⟩,
      ⟨some 2, .call 39, some 1, [.val 0, .int 18 (some 1)], [some 1, some 1], some 58⟩,
      ⟨some 3, .total .xor, some 1, [.val 1, .val 2], [some 1, some 1], none⟩,
      ⟨some 4, .total .shrWrap, some 1, [.val 0, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 5, .total .xor, some 1, [.val 3, .val 4], [some 1, some 1], none⟩], .ret (some (.val 5))⟩]

def wcheck.sha256.small_sigma1 : Fn :=
  fn 45 "sha256.small_sigma1" [1] (some 1) false 59 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .call 39, some 1, [.val 0, .int 17 (some 1)], [some 1, some 1], some 60⟩,
      ⟨some 2, .call 39, some 1, [.val 0, .int 19 (some 1)], [some 1, some 1], some 61⟩,
      ⟨some 3, .total .xor, some 1, [.val 1, .val 2], [some 1, some 1], none⟩,
      ⟨some 4, .total .shrWrap, some 1, [.val 0, .int 10 (some 1)], [some 1, some 1], none⟩,
      ⟨some 5, .total .xor, some 1, [.val 3, .val 4], [some 1, some 1], none⟩], .ret (some (.val 5))⟩]

def wcheck.expr_bits.pack_expr_data : Fn :=
  fn 46 "expr_bits.pack_expr_data" [1, 1, 1, 2, 2, 2, 2] (some 0) false 62 #[
    ⟨[(0, 1), (1, 1), (2, 1), (3, 2), (4, 2), (5, 2), (6, 2)], #[
      ⟨some 7, .total .lt, some 2, [.val 2, .int 255 (some 1)], [some 1, some 1], none⟩], .cbr (.val 7) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.val 2]⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 255 (some 1)]⟩⟩,
    ⟨[(8, 1)], #[
      ⟨some 9, .total .lt, some 2, [.val 1, .int 1048575 (some 1)], [some 1, some 1], none⟩], .cbr (.val 9) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[], #[], .br ⟨6, [.val 1]⟩⟩,
    ⟨[], #[], .br ⟨6, [.int 1048575 (some 1)]⟩⟩,
    ⟨[(10, 1)], #[], .cbr (.val 3) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[
      ⟨some 11, .total .shlWrap, some 0, [.int 1 (some 0), .int 40 (some 0)], [some 0, some 0], none⟩], .br ⟨9, [.val 11]⟩⟩,
    ⟨[], #[], .br ⟨9, [.int 0 (some 0)]⟩⟩,
    ⟨[(12, 0)], #[], .cbr (.val 4) ⟨10, []⟩ ⟨11, []⟩⟩,
    ⟨[], #[
      ⟨some 13, .total .shlWrap, some 0, [.int 1 (some 0), .int 41 (some 0)], [some 0, some 0], none⟩], .br ⟨12, [.val 13]⟩⟩,
    ⟨[], #[], .br ⟨12, [.int 0 (some 0)]⟩⟩,
    ⟨[(14, 0)], #[], .cbr (.val 5) ⟨13, []⟩ ⟨14, []⟩⟩,
    ⟨[], #[
      ⟨some 15, .total .shlWrap, some 0, [.int 1 (some 0), .int 42 (some 0)], [some 0, some 0], none⟩], .br ⟨15, [.val 15]⟩⟩,
    ⟨[], #[], .br ⟨15, [.int 0 (some 0)]⟩⟩,
    ⟨[(16, 0)], #[], .cbr (.val 6) ⟨16, []⟩ ⟨17, []⟩⟩,
    ⟨[], #[
      ⟨some 17, .total .shlWrap, some 0, [.int 1 (some 0), .int 43 (some 0)], [some 0, some 0], none⟩], .br ⟨18, [.val 17]⟩⟩,
    ⟨[], #[], .br ⟨18, [.int 0 (some 0)]⟩⟩,
    ⟨[(18, 0)], #[
      ⟨some 19, .cast .exact, some 0, [.val 0], [some 1], none⟩,
      ⟨some 20, .cast .exact, some 0, [.val 8], [some 1], none⟩,
      ⟨some 21, .total .shlWrap, some 0, [.val 20, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 22, .total .or, some 0, [.val 19, .val 21], [some 0, some 0], none⟩,
      ⟨some 23, .total .or, some 0, [.val 22, .val 12], [some 0, some 0], none⟩,
      ⟨some 24, .total .or, some 0, [.val 23, .val 14], [some 0, some 0], none⟩,
      ⟨some 25, .total .or, some 0, [.val 24, .val 16], [some 0, some 0], none⟩,
      ⟨some 26, .total .or, some 0, [.val 25, .val 18], [some 0, some 0], none⟩,
      ⟨some 27, .cast .exact, some 0, [.val 10], [some 1], none⟩,
      ⟨some 28, .total .shlWrap, some 0, [.val 27, .int 44 (some 0)], [some 0, some 0], none⟩,
      ⟨some 29, .total .or, some 0, [.val 26, .val 28], [some 0, some 0], none⟩], .ret (some (.val 29))⟩]

def wcheck.expr_bits.mix_hash32 : Fn :=
  fn 47 "expr_bits.mix_hash32" [1, 1] (some 1) false 63 #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .total .mulWrap, some 1, [.val 1, .int 3432918353 (some 1)], [some 1, some 1], none⟩,
      ⟨some 3, .total .shrWrap, some 1, [.val 2, .int 15 (some 1)], [some 1, some 1], none⟩,
      ⟨some 4, .total .xor, some 1, [.val 2, .val 3], [some 1, some 1], none⟩,
      ⟨some 5, .total .mulWrap, some 1, [.val 4, .int 461845907 (some 1)], [some 1, some 1], none⟩,
      ⟨some 6, .total .xor, some 1, [.val 0, .val 5], [some 1, some 1], none⟩,
      ⟨some 7, .total .shrWrap, some 1, [.val 6, .int 19 (some 1)], [some 1, some 1], none⟩,
      ⟨some 8, .total .shlWrap, some 1, [.val 6, .int 13 (some 1)], [some 1, some 1], none⟩,
      ⟨some 9, .total .or, some 1, [.val 7, .val 8], [some 1, some 1], none⟩,
      ⟨some 10, .total .mulWrap, some 1, [.val 9, .int 5 (some 1)], [some 1, some 1], none⟩,
      ⟨some 11, .total .addWrap, some 1, [.val 10, .int 3864292196 (some 1)], [some 1, some 1], none⟩], .ret (some (.val 11))⟩]

def wcheck : Module := ⟨wcheck.tables, .checked, #[
    some wcheck.level_bits.level_mk_data,
    some wcheck.level_bits.level_data_hash,
    some wcheck.level_bits.level_data_depth,
    some wcheck.level_bits.level_data_has_mvar,
    some wcheck.level_bits.level_data_has_param,
    some wcheck.expr_bits.expr_mk_app_data,
    some wcheck.expr_bits.expr_data_hash,
    some wcheck.expr_bits.expr_data_approx_depth,
    some wcheck.expr_bits.expr_data_loose_bvar_range,
    some wcheck.expr_bits.expr_data_has_fvar,
    some wcheck.expr_bits.expr_data_has_expr_mvar,
    some wcheck.expr_bits.expr_data_has_level_mvar,
    some wcheck.expr_bits.expr_data_has_level_param,
    some wcheck.binder_bits.binder_info_hash,
    some wcheck.binder_bits.binder_is_explicit,
    some wcheck.binder_bits.binder_is_implicit,
    some wcheck.binder_bits.binder_is_strict_implicit,
    some wcheck.binder_bits.binder_is_inst_implicit,
    some wcheck.utf8_bits.rt_get_utf8_size,
    some wcheck.utf8_bits.char_utf8_size,
    some wcheck.utf8_bits.utf8_verify_2,
    some wcheck.utf8_bits.utf8_verify_3,
    some wcheck.utf8_bits.utf8_verify_4,
    some wcheck.utf8_bits.utf8_assemble_4_unchecked,
    some wcheck.arena_ast.slot_start,
    some wcheck.bytes_util.hex_lower,
    some wcheck.bytes_util.lean_mix_hash64,
    some wcheck.lkernel.cache_slot_u32,
    some wcheck.lkernel.cache_slot_pair,
    some wcheck.lkernel.memo_key,
    some wcheck.lkernel.memo_slot,
    some wcheck.lkernel.hint_gt,
    some wcheck.olean_io.memo_hash,
    some wcheck.olean_io.is_imm,
    some wcheck.olean_io.imm_val,
    some wcheck.olean_io.is_ident_byte,
    some wcheck.olean_io.is_space_byte,
    some wcheck.olean_io.w_imm,
    some wcheck.olean_io.w_level_data_zero,
    some wcheck.sha256.rotr32,
    some wcheck.sha256.choose,
    some wcheck.sha256.majority,
    some wcheck.sha256.big_sigma0,
    some wcheck.sha256.big_sigma1,
    some wcheck.sha256.small_sigma0,
    some wcheck.sha256.small_sigma1,
    some wcheck.expr_bits.pack_expr_data,
    some wcheck.expr_bits.mix_hash32]⟩

abbrev wcheck.at.level_bits.level_mk_data : FnId := 0
abbrev wcheck.at.level_bits.level_data_hash : FnId := 1
abbrev wcheck.at.level_bits.level_data_depth : FnId := 2
abbrev wcheck.at.level_bits.level_data_has_mvar : FnId := 3
abbrev wcheck.at.level_bits.level_data_has_param : FnId := 4
abbrev wcheck.at.expr_bits.expr_mk_app_data : FnId := 5
abbrev wcheck.at.expr_bits.expr_data_hash : FnId := 6
abbrev wcheck.at.expr_bits.expr_data_approx_depth : FnId := 7
abbrev wcheck.at.expr_bits.expr_data_loose_bvar_range : FnId := 8
abbrev wcheck.at.expr_bits.expr_data_has_fvar : FnId := 9
abbrev wcheck.at.expr_bits.expr_data_has_expr_mvar : FnId := 10
abbrev wcheck.at.expr_bits.expr_data_has_level_mvar : FnId := 11
abbrev wcheck.at.expr_bits.expr_data_has_level_param : FnId := 12
abbrev wcheck.at.binder_bits.binder_info_hash : FnId := 13
abbrev wcheck.at.binder_bits.binder_is_explicit : FnId := 14
abbrev wcheck.at.binder_bits.binder_is_implicit : FnId := 15
abbrev wcheck.at.binder_bits.binder_is_strict_implicit : FnId := 16
abbrev wcheck.at.binder_bits.binder_is_inst_implicit : FnId := 17
abbrev wcheck.at.utf8_bits.rt_get_utf8_size : FnId := 18
abbrev wcheck.at.utf8_bits.char_utf8_size : FnId := 19
abbrev wcheck.at.utf8_bits.utf8_verify_2 : FnId := 20
abbrev wcheck.at.utf8_bits.utf8_verify_3 : FnId := 21
abbrev wcheck.at.utf8_bits.utf8_verify_4 : FnId := 22
abbrev wcheck.at.utf8_bits.utf8_assemble_4_unchecked : FnId := 23
abbrev wcheck.at.arena_ast.slot_start : FnId := 24
abbrev wcheck.at.bytes_util.hex_lower : FnId := 25
abbrev wcheck.at.bytes_util.lean_mix_hash64 : FnId := 26
abbrev wcheck.at.lkernel.cache_slot_u32 : FnId := 27
abbrev wcheck.at.lkernel.cache_slot_pair : FnId := 28
abbrev wcheck.at.lkernel.memo_key : FnId := 29
abbrev wcheck.at.lkernel.memo_slot : FnId := 30
abbrev wcheck.at.lkernel.hint_gt : FnId := 31
abbrev wcheck.at.olean_io.memo_hash : FnId := 32
abbrev wcheck.at.olean_io.is_imm : FnId := 33
abbrev wcheck.at.olean_io.imm_val : FnId := 34
abbrev wcheck.at.olean_io.is_ident_byte : FnId := 35
abbrev wcheck.at.olean_io.is_space_byte : FnId := 36
abbrev wcheck.at.olean_io.w_imm : FnId := 37
abbrev wcheck.at.olean_io.w_level_data_zero : FnId := 38
abbrev wcheck.at.sha256.rotr32 : FnId := 39
abbrev wcheck.at.sha256.choose : FnId := 40
abbrev wcheck.at.sha256.majority : FnId := 41
abbrev wcheck.at.sha256.big_sigma0 : FnId := 42
abbrev wcheck.at.sha256.big_sigma1 : FnId := 43
abbrev wcheck.at.sha256.small_sigma0 : FnId := 44
abbrev wcheck.at.sha256.small_sigma1 : FnId := 45
abbrev wcheck.at.expr_bits.pack_expr_data : FnId := 46
abbrev wcheck.at.expr_bits.mix_hash32 : FnId := 47

end Ir.Code
