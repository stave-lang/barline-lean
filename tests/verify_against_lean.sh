#!/bin/sh
# Cross-verification harness for barline-lean against an official Lean 4.37.1 toolchain.
# Runs all 5 verification gates inside a temporary directory and leaves the repository untouched.
set -u

PASS=0
FAIL=0
SKIP=0
SUMMARY=""

BARLINE_ARG=""
LEAN_BIN=""
LEAN_SYSROOT_ARG=""
BARLINE_ONLY=0
IRCODE="${IRCODE_BIN:-}"

usage() {
  cat <<'EOF'
Usage: sh tests/verify_against_lean.sh --barline <path/to/barline-lean> [--lean-bin <dir>] [--lean-sysroot <dir>] [--barline-only] [--ircode <path/to/ircode>]

Options:
  --barline <path>      Path to barline-lean executable (required)
  --lean-bin <dir>      Directory containing lean/lake (default: dirname of `command -v lean`)
  --lean-sysroot <dir>  Lean sysroot containing lib/lean/*.olean (default: $LEAN_SYSROOT or parent of --lean-bin)
  --barline-only        Run gates using barline-lean only (for pull requests)
  --ircode <path>       Path to ircode binary (default: $IRCODE_BIN)
  -h, --help            Show this help message
EOF
}

record_result() {
  _status="$1"
  _label="$2"
  case "$_status" in
    PASS) PASS=$((PASS + 1)) ;;
    FAIL) FAIL=$((FAIL + 1)) ;;
    SKIP) SKIP=$((SKIP + 1)) ;;
  esac
  printf '[%s] %s\n' "$_status" "$_label"
  _line="$(printf '  %-4s  %s' "$_status" "$_label")"
  if [ -z "$SUMMARY" ]; then
    SUMMARY="$_line"
  else
    SUMMARY="$SUMMARY
$_line"
  fi
}

record_pass() { record_result PASS "$1"; }
record_fail() { record_result FAIL "$1"; }
record_skip() { record_result SKIP "$1"; }

resolve_abs() {
  _ra_path="$1"
  if [ -d "$_ra_path" ]; then
    (cd "$_ra_path" 2>/dev/null && pwd)
  else
    _ra_dir="$(dirname "$_ra_path")"
    _ra_base="$(basename "$_ra_path")"
    (cd "$_ra_dir" 2>/dev/null && printf '%s/%s\n' "$(pwd)" "$_ra_base")
  fi
}

show_tail() {
  _st_file="$1"
  if [ -s "$_st_file" ]; then
    tail -n 20 "$_st_file" | sed 's/^/    /' >&2
  fi
}

extract_axiom_names() {
  awk '
    /does not depend on any axioms/ {
      next
    }
    /depends on axioms:[[:space:]]*\[/ {
      line = $0
      sub(/.*depends on axioms:[[:space:]]*\[/, "", line)
      sub(/\].*/, "", line)
      n = split(line, arr, /,/)
      for (i = 1; i <= n; i++) {
        ax = arr[i]
        gsub(/^[[:space:]]+|[[:space:]]+$/, "", ax)
        if (ax != "") print ax
      }
    }
  ' "$1" | sort -u
}

count_axiom_lines() {
  grep -c -E 'depends on axioms:[[:space:]]*\[|does not depend on any axioms' "$1" 2>/dev/null || true
}

build_formal_lean_path() {
  _bf_formal="$1"
  _bf_prefix="$2"
  _bf_lp="$_bf_formal/.lake/build/lib/lean"
  if [ -d "$_bf_formal/.lake/packages" ]; then
    for _bf_pkg in "$_bf_formal/.lake/packages"/*; do
      [ -e "$_bf_pkg" ] || continue
      if [ -d "$_bf_pkg/.lake/build/lib/lean" ]; then
        _bf_lp="$_bf_lp:$_bf_pkg/.lake/build/lib/lean"
      fi
      for _bf_sub in "$_bf_pkg"/*; do
        [ -d "$_bf_sub/.lake/build/lib/lean" ] || continue
        _bf_lp="$_bf_lp:$_bf_sub/.lake/build/lib/lean"
      done
    done
  fi
  printf '%s:%s/lib/lean\n' "$_bf_lp" "$_bf_prefix"
}

validate_json_lines() {
  _vj_file="$1"
  if [ ! -s "$_vj_file" ]; then
    return 1
  fi
  if command -v python3 >/dev/null 2>&1; then
    python3 -c '
import json, sys
count = 0
with open(sys.argv[1], "r", encoding="utf-8") as fh:
    for idx, raw in enumerate(fh, 1):
        line = raw.strip()
        if not line:
            continue
        obj = json.loads(line)
        if not isinstance(obj, dict) or "severity" not in obj:
            print(f"line {idx}: JSON object missing \"severity\"", file=sys.stderr)
            sys.exit(1)
        count += 1
if count == 0:
    print("no JSON lines emitted", file=sys.stderr)
    sys.exit(1)
' "$_vj_file"
  else
    awk '
      /^[[:space:]]*$/ { next }
      /^[[:space:]]*\{.*"[[:space:]]*severity[[:space:]]*"[[:space:]]*:.*\}[[:space:]]*$/ { count++; next }
      /^[[:space:]]*\{.*"severity".*\}[[:space:]]*$/ { count++; next }
      { print "invalid JSON line at NR=" NR ": " $0 > "/dev/stderr"; bad=1; exit 1 }
      END { if (bad || count == 0) exit 1 }
    ' "$_vj_file"
  fi
}

while [ $# -gt 0 ]; do
  case "$1" in
    --barline)
      if [ $# -lt 2 ]; then
        printf 'error: --barline requires a path\n' >&2
        usage >&2
        exit 2
      fi
      BARLINE_ARG="$2"
      shift 2
      ;;
    --lean-bin)
      if [ $# -lt 2 ]; then
        printf 'error: --lean-bin requires a directory\n' >&2
        usage >&2
        exit 2
      fi
      LEAN_BIN="$2"
      shift 2
      ;;
    --lean-sysroot)
      if [ $# -lt 2 ]; then
        printf 'error: --lean-sysroot requires a directory\n' >&2
        usage >&2
        exit 2
      fi
      LEAN_SYSROOT_ARG="$2"
      shift 2
      ;;
    --barline-only)
      BARLINE_ONLY=1
      shift
      ;;
    --ircode)
      if [ $# -lt 2 ]; then
        printf 'error: --ircode requires a path\n' >&2
        usage >&2
        exit 2
      fi
      IRCODE="$2"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      printf 'error: unknown argument: %s\n' "$1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if [ -z "$BARLINE_ARG" ]; then
  printf 'error: --barline is required\n' >&2
  usage >&2
  exit 2
fi

BARLINE="$(resolve_abs "$BARLINE_ARG")"
if [ -z "$BARLINE" ] || [ ! -x "$BARLINE" ]; then
  printf 'error: barline executable not found or not executable: %s\n' "$BARLINE_ARG" >&2
  exit 2
fi

if [ "$BARLINE_ONLY" -eq 1 ]; then
  if [ -n "$LEAN_SYSROOT_ARG" ]; then
    LEAN_PREFIX="$(resolve_abs "$LEAN_SYSROOT_ARG")"
  elif [ -n "${LEAN_SYSROOT:-}" ]; then
    LEAN_PREFIX="$(resolve_abs "$LEAN_SYSROOT")"
  elif [ -n "$LEAN_BIN" ]; then
    LEAN_PREFIX="$(dirname "$(resolve_abs "$LEAN_BIN")")"
  else
    LEAN_CMD="$(command -v lean 2>/dev/null || true)"
    if [ -n "$LEAN_CMD" ]; then
      LEAN_PREFIX="$(dirname "$(dirname "$(resolve_abs "$LEAN_CMD")")")"
    else
      LEAN_PREFIX=""
    fi
  fi
  if [ -z "$LEAN_PREFIX" ] || [ ! -d "$LEAN_PREFIX/lib/lean" ]; then
    printf 'error: lean sysroot lib/lean not found; pass --lean-sysroot <dir>\n' >&2
    exit 2
  fi
else
  if [ -z "$LEAN_BIN" ]; then
    LEAN_CMD="$(command -v lean 2>/dev/null || true)"
    if [ -z "$LEAN_CMD" ]; then
      printf 'error: lean not found on PATH; pass --lean-bin <dir>\n' >&2
      exit 2
    fi
    LEAN_BIN="$(dirname "$LEAN_CMD")"
  fi
  LEAN_BIN="$(resolve_abs "$LEAN_BIN")"
  if [ -z "$LEAN_BIN" ] || [ ! -x "$LEAN_BIN/lean" ]; then
    printf 'error: official lean binary not found in %s\n' "$LEAN_BIN" >&2
    exit 2
  fi
  if [ ! -x "$LEAN_BIN/lake" ]; then
    printf 'error: official lake binary not found in %s\n' "$LEAN_BIN" >&2
    exit 2
  fi
  LEAN_PREFIX="$(dirname "$LEAN_BIN")"
fi

if [ -n "$IRCODE" ]; then
  IRCODE="$(resolve_abs "$IRCODE")"
fi

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

mkdir -p "$WORK/dropin" "$WORK/interop_a" "$WORK/interop_b"
ln -s "$BARLINE" "$WORK/dropin/lean"
ln -s "$BARLINE" "$WORK/dropin/lake"

printf 'barline-lean cross-verification\n'
printf '  root:     %s\n' "$ROOT"
printf '  barline:  %s\n' "$BARLINE"
if [ "$BARLINE_ONLY" -eq 1 ]; then
  printf '  mode:     barline-only\n'
  printf '  sysroot:  %s\n' "$LEAN_PREFIX"
else
  printf '  lean-bin: %s\n' "$LEAN_BIN"
fi
printf '  work:     %s\n\n' "$WORK"

# ---------------------------------------------------------------------------
# Gate 1: Formal IR proofs checked by original Lean/Lake (skipped in --barline-only)
# ---------------------------------------------------------------------------
if [ "$BARLINE_ONLY" -eq 1 ]; then
  printf '=== Gate 1: IR extraction drift check ===\n'
else
  printf '=== Gate 1: Formal IR proofs checked by original Lean/Lake ===\n'

  if "$LEAN_BIN/lake" --dir "$ROOT/formal" build > "$WORK/g1_lake.out" 2> "$WORK/g1_lake.err"; then
    if "$LEAN_BIN/lake" --dir "$ROOT/formal" env lean "$ROOT/formal/Axioms.lean" > "$WORK/g1_axioms.out" 2> "$WORK/g1_axioms.err"; then
      cat "$WORK/g1_axioms.out" "$WORK/g1_axioms.err" > "$WORK/g1_axioms.all"
      if grep -q 'sorryAx' "$WORK/g1_axioms.all"; then
        record_fail "Gate 1a: formal/ Axioms.lean audit (found sorryAx)"
        show_tail "$WORK/g1_axioms.all"
      else
        record_pass "Gate 1a: formal/ built and Axioms.lean verified by original lake/lean"
      fi
    else
      record_fail "Gate 1a: formal/ Axioms.lean check failed"
      show_tail "$WORK/g1_axioms.err"
    fi
  else
    record_fail "Gate 1a: original lake --dir formal build failed"
    show_tail "$WORK/g1_lake.err"
  fi
fi

STAVE_CMD="${STAVE_BIN:-}"
if [ -z "$STAVE_CMD" ]; then
  STAVE_CMD="$(command -v stave 2>/dev/null || true)"
fi
if [ -n "$IRCODE" ] && [ -x "$IRCODE" ] && [ -n "$STAVE_CMD" ] && [ -x "$STAVE_CMD" ]; then
  mkdir -p "$WORK/ir_dump"
  if "$STAVE_CMD" check "$ROOT" --release --target aarch64-linux --dump=ir --dump-dir "$WORK/ir_dump" > "$WORK/g1_dump.out" 2> "$WORK/g1_dump.err"; then
    if [ -s "$WORK/ir_dump/ir.txt" ]; then
      _ir_roots="$(sed -n 's/.*fn [0-9][0-9]* "\([^"]*\)".*/\1/p' "$ROOT/formal/Extracted/BarlineLeanIr.lean")"
      if [ -n "$_ir_roots" ] && "$IRCODE" "$WORK/ir_dump/ir.txt" $_ir_roots > "$WORK/ir_dump/fresh.lean" 2> "$WORK/g1_ir.err"; then
        if cmp -s "$WORK/ir_dump/fresh.lean" "$ROOT/formal/Extracted/BarlineLeanIr.lean"; then
          record_pass "Gate 1b: IR extraction drift check (byte-exact match)"
        else
          record_fail "Gate 1b: IR extraction drift check (fresh output differs from tracked file)"
          diff -u "$ROOT/formal/Extracted/BarlineLeanIr.lean" "$WORK/ir_dump/fresh.lean" | head -n 20 | sed 's/^/    /' >&2 || true
        fi
      else
        record_fail "Gate 1b: IR extraction drift check (ircode failed)"
        show_tail "$WORK/g1_ir.err"
      fi
    else
      record_fail "Gate 1b: IR extraction drift check (empty ir.txt)"
    fi
  else
    record_fail "Gate 1b: IR extraction drift check (stave IR dump failed)"
    show_tail "$WORK/g1_dump.err"
  fi
else
  _skip_reason=""
  if [ -z "$IRCODE" ] || [ ! -x "$IRCODE" ]; then
    _skip_reason="ircode missing or not executable"
  fi
  if [ -z "$STAVE_CMD" ] || [ ! -x "$STAVE_CMD" ]; then
    if [ -n "$_skip_reason" ]; then
      _skip_reason="$_skip_reason, stave missing"
    else
      _skip_reason="stave missing"
    fi
  fi
  record_skip "Gate 1b: IR extraction drift check (not checked: $_skip_reason)"
fi

# ---------------------------------------------------------------------------
# Gate 2: barline-lean builds formal/ from scratch; original lean/leanchecker audit
# ---------------------------------------------------------------------------
printf '\n=== Gate 2: barline-lean builds formal/, original lean audits .oleans ===\n'

mkdir -p "$WORK/formal_copy"
for _entry in "$ROOT/formal"/*; do
  [ -e "$_entry" ] || continue
  _base="$(basename "$_entry")"
  [ "$_base" = ".lake" ] && continue
  cp -R "$_entry" "$WORK/formal_copy/$_base"
done
if [ -e "$ROOT/formal/.lake/packages" ]; then
  mkdir -p "$WORK/formal_copy/.lake"
  ln -s "$ROOT/formal/.lake/packages" "$WORK/formal_copy/.lake/packages"
fi

G2_BUILD_OK=0
if LEAN_SYSROOT="$LEAN_PREFIX" "$WORK/dropin/lake" --dir "$WORK/formal_copy" build > "$WORK/g2_build.out" 2> "$WORK/g2_build.err"; then
  record_pass "Gate 2a: barline-lean drop-in lake build of formal/ from scratch"
  G2_BUILD_OK=1
else
  record_fail "Gate 2a: barline-lean drop-in lake build of formal/ failed"
  # Like the original, our lake prints the errors of a module on stdout
  grep '^error' "$WORK/g2_build.out" | head -n 20 | sed 's/^/    /' >&2
  show_tail "$WORK/g2_build.err"
fi

G2_LEAN_PATH="$(build_formal_lean_path "$WORK/formal_copy" "$LEAN_PREFIX")"
if [ "$G2_BUILD_OK" -eq 1 ]; then
  if [ "$BARLINE_ONLY" -eq 1 ]; then
    if LEAN_SYSROOT="$LEAN_PREFIX" LEAN_PATH="$G2_LEAN_PATH" "$BARLINE" "$WORK/formal_copy/Axioms.lean" > "$WORK/g2_audit.out" 2> "$WORK/g2_audit.err"; then
      cat "$WORK/g2_audit.out" "$WORK/g2_audit.err" > "$WORK/g2_audit.all"
      if grep -q 'sorryAx' "$WORK/g2_audit.all"; then
        record_fail "Gate 2b: barline-lean audit of barline-built Axioms.lean (found sorryAx)"
        show_tail "$WORK/g2_audit.all"
      else
        record_pass "Gate 2b: barline-lean audited barline-built formal/ Axioms.lean"
      fi
    else
      record_fail "Gate 2b: barline-lean rejected barline-built formal/ Axioms.lean"
      show_tail "$WORK/g2_audit.err"
    fi
  else
    if LEAN_PATH="$G2_LEAN_PATH" "$LEAN_BIN/lean" "$WORK/formal_copy/Axioms.lean" > "$WORK/g2_audit.out" 2> "$WORK/g2_audit.err"; then
      cat "$WORK/g2_audit.out" "$WORK/g2_audit.err" > "$WORK/g2_audit.all"
      if grep -q 'sorryAx' "$WORK/g2_audit.all"; then
        record_fail "Gate 2b: original lean audit of barline-built Axioms.lean (found sorryAx)"
        show_tail "$WORK/g2_audit.all"
      else
        record_pass "Gate 2b: original lean audited barline-built formal/ Axioms.lean"
      fi
    else
      record_fail "Gate 2b: original lean rejected barline-built formal/ Axioms.lean"
      show_tail "$WORK/g2_audit.err"
    fi

    if [ -x "$LEAN_BIN/leanchecker" ]; then
      if PATH="$LEAN_BIN:$PATH" LEAN_PATH="$G2_LEAN_PATH" "$LEAN_BIN/leanchecker" Axioms > "$WORK/g2_chk.out" 2> "$WORK/g2_chk.err"; then
        record_pass "Gate 2c: leanchecker verified barline-built Axioms"
      else
        record_fail "Gate 2c: leanchecker rejected barline-built Axioms"
        show_tail "$WORK/g2_chk.err"
      fi
    else
      record_skip "Gate 2c: leanchecker audit of barline-built Axioms (not checked: leanchecker missing)"
    fi
  fi
else
  if [ "$BARLINE_ONLY" -eq 1 ]; then
    record_skip "Gate 2b: barline-lean audit of barline-built formal/ (skipped: Gate 2a failed)"
  else
    record_skip "Gate 2b: original lean audit of barline-built formal/ (skipped: Gate 2a failed)"
    record_skip "Gate 2c: leanchecker audit of barline-built Axioms (skipped: Gate 2a failed)"
  fi
fi

# ---------------------------------------------------------------------------
# Gate 3: Bidirectional .olean module interop (OleanProducer / OleanConsumer)
# ---------------------------------------------------------------------------
printf '\n=== Gate 3: Bidirectional .olean module interop ===\n'

if [ "$BARLINE_ONLY" -eq 1 ]; then
  G3B_OK=0
  if LEAN_SYSROOT="$LEAN_PREFIX" "$WORK/dropin/lean" "$ROOT/tests/valid/OleanProducer.lean" -o "$WORK/interop_b/OleanProducer.olean" > "$WORK/g3a_prod.out" 2> "$WORK/g3a_prod.err"; then
    if LEAN_SYSROOT="$LEAN_PREFIX" LEAN_PATH="$WORK/interop_b:$LEAN_PREFIX/lib/lean" "$WORK/dropin/lean" "$ROOT/tests/valid/OleanConsumer.lean" -o "$WORK/interop_b/OleanConsumer.olean" > "$WORK/g3a_cons.out" 2> "$WORK/g3a_cons.err"; then
      record_pass "Gate 3a: barline-lean OleanProducer.olean -> barline-lean OleanConsumer.olean"
      G3B_OK=1
    else
      record_fail "Gate 3a: barline-lean failed consuming barline-lean OleanProducer.olean"
      show_tail "$WORK/g3a_cons.err"
    fi
  else
    record_fail "Gate 3a: barline-lean failed producing OleanProducer.olean"
    show_tail "$WORK/g3a_prod.err"
  fi

  mkdir -p "$WORK/notes_bar"
  _rc=0
  LEAN_SYSROOT="$LEAN_PREFIX" "$BARLINE" "$ROOT/tests/modules/NotesProducer.lean" -o "$WORK/notes_bar/NotesProducer.olean" > "$WORK/notes_bar/p.out" 2>&1 || _rc=$?
  for _f in NotesConsumer NotesHidden NotesProtected; do
    cp "$ROOT/tests/modules/$_f.lean" "$WORK/notes_bar/$_f.lean"
    _frc=0
    (cd "$WORK/notes_bar" && LEAN_SYSROOT="$LEAN_PREFIX" LEAN_PATH="$WORK/notes_bar:$LEAN_PREFIX/lib/lean" "$BARLINE" "$_f.lean") > "$WORK/notes_bar/$_f.out" 2>&1 || _frc=$?
    echo "$_f $_frc" >> "$WORK/notes_bar/rc"
  done
  echo "NotesProducer $_rc" >> "$WORK/notes_bar/rc"
  if [ "$(tr '\n' ' ' < "$WORK/notes_bar/rc")" != "NotesConsumer 0 NotesHidden 1 NotesProtected 1 NotesProducer 0 " ]; then
    record_fail "Gate 3c: barline-lean gives $(tr '\n' ' ' < "$WORK/notes_bar/rc")"
    show_tail "$WORK/notes_bar/p.out"
    show_tail "$WORK/notes_bar/NotesConsumer.out"
  else
    record_pass "Gate 3c: attributes, instances, macros and default arguments reach importing modules"
  fi

  mkdir -p "$WORK/otherbuild_bar"
  { head -c 40 "$WORK/notes_bar/NotesProducer.olean"; printf 'f'; tail -c +42 "$WORK/notes_bar/NotesProducer.olean"; } > "$WORK/otherbuild_bar/NotesProducer.olean"
  _rc=0
  LEAN_SYSROOT="$LEAN_PREFIX" LEAN_PATH="$WORK/otherbuild_bar:$LEAN_PREFIX/lib/lean" "$BARLINE" "$ROOT/tests/modules/NotesConsumer.lean" > "$WORK/otherbuild_bar/out" 2>&1 || _rc=$?
  if [ "$_rc" -ne 0 ] && grep -q 'incompatible header' "$WORK/otherbuild_bar/out"; then
    record_pass "Gate 3d (bar): .olean of another Lean build is refused"
  else
    record_fail "Gate 3d (bar): .olean of another Lean build (exit $_rc)"
    show_tail "$WORK/otherbuild_bar/out"
  fi
else
  # Direction A: barline-lean -> original lean
  G3A_OK=0
  if LEAN_SYSROOT="$LEAN_PREFIX" "$WORK/dropin/lean" "$ROOT/tests/valid/OleanProducer.lean" -o "$WORK/interop_a/OleanProducer.olean" > "$WORK/g3a_prod.out" 2> "$WORK/g3a_prod.err"; then
    if LEAN_PATH="$WORK/interop_a:$LEAN_PREFIX/lib/lean" "$LEAN_BIN/lean" "$ROOT/tests/valid/OleanConsumer.lean" -o "$WORK/interop_a/OleanConsumer.olean" > "$WORK/g3a_cons.out" 2> "$WORK/g3a_cons.err"; then
      record_pass "Gate 3a: barline-lean OleanProducer.olean -> original lean OleanConsumer.olean"
      G3A_OK=1
    else
      record_fail "Gate 3a: original lean failed consuming barline-lean OleanProducer.olean"
      show_tail "$WORK/g3a_cons.err"
    fi
  else
    record_fail "Gate 3a: barline-lean failed producing OleanProducer.olean"
    show_tail "$WORK/g3a_prod.err"
  fi

  if [ "$G3A_OK" -eq 1 ]; then
    if [ -x "$LEAN_BIN/leanchecker" ]; then
      if PATH="$LEAN_BIN:$PATH" LEAN_PATH="$WORK/interop_a:$LEAN_PREFIX/lib/lean" "$LEAN_BIN/leanchecker" OleanConsumer > "$WORK/g3a_chk.out" 2> "$WORK/g3a_chk.err"; then
        record_pass "Gate 3a-chk: leanchecker verified OleanConsumer (Direction A)"
      else
        record_fail "Gate 3a-chk: leanchecker rejected OleanConsumer (Direction A)"
        show_tail "$WORK/g3a_chk.err"
      fi
    else
      record_skip "Gate 3a-chk: leanchecker Direction A (not checked: leanchecker missing)"
    fi
  else
    record_skip "Gate 3a-chk: leanchecker Direction A (skipped: Gate 3a failed)"
  fi

  # Direction B: original lean -> barline-lean -> original lean
  G3B_OK=0
  if "$LEAN_BIN/lean" "$ROOT/tests/valid/OleanProducer.lean" -o "$WORK/interop_b/OleanProducer.olean" > "$WORK/g3b_prod.out" 2> "$WORK/g3b_prod.err"; then
    if LEAN_SYSROOT="$LEAN_PREFIX" LEAN_PATH="$WORK/interop_b:$LEAN_PREFIX/lib/lean" "$WORK/dropin/lean" "$ROOT/tests/valid/OleanConsumer.lean" -o "$WORK/interop_b/OleanConsumer.olean" > "$WORK/g3b_cons.out" 2> "$WORK/g3b_cons.err"; then
      record_pass "Gate 3b: original lean OleanProducer.olean -> barline-lean OleanConsumer.olean"
      G3B_OK=1
    else
      record_fail "Gate 3b: barline-lean failed consuming original lean OleanProducer.olean"
      show_tail "$WORK/g3b_cons.err"
    fi
  else
    record_fail "Gate 3b: original lean failed producing OleanProducer.olean"
    show_tail "$WORK/g3b_prod.err"
  fi

  if [ "$G3B_OK" -eq 1 ]; then
    if [ -x "$LEAN_BIN/leanchecker" ]; then
      if PATH="$LEAN_BIN:$PATH" LEAN_PATH="$WORK/interop_b:$LEAN_PREFIX/lib/lean" "$LEAN_BIN/leanchecker" OleanConsumer > "$WORK/g3b_chk.out" 2> "$WORK/g3b_chk.err"; then
        record_pass "Gate 3b-chk: leanchecker verified barline-lean OleanConsumer.olean"
      else
        record_fail "Gate 3b-chk: leanchecker rejected barline-lean OleanConsumer.olean"
        show_tail "$WORK/g3b_chk.err"
      fi
    else
      printf 'import OleanConsumer\n' > "$WORK/check_consumer_b.lean"
      if LEAN_PATH="$WORK/interop_b:$LEAN_PREFIX/lib/lean" "$LEAN_BIN/lean" "$WORK/check_consumer_b.lean" > "$WORK/g3b_chk.out" 2> "$WORK/g3b_chk.err"; then
        record_pass "Gate 3b-chk: original lean imported barline-lean OleanConsumer.olean"
      else
        record_fail "Gate 3b-chk: original lean failed importing barline-lean OleanConsumer.olean"
        show_tail "$WORK/g3b_chk.err"
      fi
    fi
  else
    record_skip "Gate 3b-chk: original lean validation of Direction B (skipped: Gate 3b failed)"
  fi

  # Direction C: attributes, instances, macros and default arguments of a module, for its importers.
  # Each compiler reads its own files; the source of the first module is out of reach.
  for _who in orig bar; do
    mkdir -p "$WORK/notes_$_who"
    if [ "$_who" = orig ]; then _bin="$LEAN_BIN/lean"; else _bin="$BARLINE"; fi
    _rc=0
    LEAN_SYSROOT="$LEAN_PREFIX" "$_bin" "$ROOT/tests/modules/NotesProducer.lean" -o "$WORK/notes_$_who/NotesProducer.olean" > "$WORK/notes_$_who/p.out" 2>&1 || _rc=$?
    for _f in NotesConsumer NotesHidden NotesProtected; do
      cp "$ROOT/tests/modules/$_f.lean" "$WORK/notes_$_who/$_f.lean"
      _frc=0
      (cd "$WORK/notes_$_who" && LEAN_SYSROOT="$LEAN_PREFIX" LEAN_PATH="$WORK/notes_$_who:$LEAN_PREFIX/lib/lean" "$_bin" "$_f.lean") > "$WORK/notes_$_who/$_f.out" 2>&1 || _frc=$?
      echo "$_f $_frc" >> "$WORK/notes_$_who/rc"
    done
    echo "NotesProducer $_rc" >> "$WORK/notes_$_who/rc"
  done
  if [ "$(tr '\n' ' ' < "$WORK/notes_orig/rc")" != "NotesConsumer 0 NotesHidden 1 NotesProtected 1 NotesProducer 0 " ]; then
    record_fail "Gate 3c: original lean gives $(tr '\n' ' ' < "$WORK/notes_orig/rc")"
  elif ! cmp -s "$WORK/notes_orig/rc" "$WORK/notes_bar/rc"; then
    record_fail "Gate 3c: barline-lean gives $(tr '\n' ' ' < "$WORK/notes_bar/rc")"
    show_tail "$WORK/notes_bar/p.out"
    show_tail "$WORK/notes_bar/NotesConsumer.out"
  elif ! cmp -s "$WORK/notes_orig/NotesConsumer.out" "$WORK/notes_bar/NotesConsumer.out"; then
    record_fail "Gate 3c: the types that #check prints differ"
    show_tail "$WORK/notes_bar/NotesConsumer.out"
  else
    record_pass "Gate 3c: attributes, instances, macros and default arguments reach importing modules"
  fi

  # A module of another build of Lean is refused, and so is a changed one of ours
  for _who in orig bar; do
    mkdir -p "$WORK/otherbuild_$_who"
    { head -c 40 "$WORK/notes_orig/NotesProducer.olean"; printf 'f'; tail -c +42 "$WORK/notes_orig/NotesProducer.olean"; } > "$WORK/otherbuild_$_who/NotesProducer.olean"
    if [ "$_who" = orig ]; then _bin="$LEAN_BIN/lean"; else _bin="$BARLINE"; fi
    _rc=0
    LEAN_SYSROOT="$LEAN_PREFIX" LEAN_PATH="$WORK/otherbuild_$_who:$LEAN_PREFIX/lib/lean" "$_bin" "$ROOT/tests/modules/NotesConsumer.lean" > "$WORK/otherbuild_$_who/out" 2>&1 || _rc=$?
    if [ "$_rc" -ne 0 ] && grep -q 'incompatible header' "$WORK/otherbuild_$_who/out"; then
      record_pass "Gate 3d ($_who): .olean of another Lean build is refused"
    else
      record_fail "Gate 3d ($_who): .olean of another Lean build (exit $_rc)"
      show_tail "$WORK/otherbuild_$_who/out"
    fi
  done
fi

# ---------------------------------------------------------------------------
# Gate 4: Differential valid, --run, --json profiler, and negative soundness
# ---------------------------------------------------------------------------
printf '\n=== Gate 4: Differential valid, --run, --json, and negative tests ===\n'

G4_LP="$WORK/interop_b:$LEAN_PREFIX/lib/lean"
for _f in "$ROOT/tests/valid"/*.lean; do
  [ -f "$_f" ] || continue
  _name="$(basename "$_f")"
  _stem="$(basename "$_f" .lean)"

  _orig_rc=0
  _bar_rc=0
  if [ "$BARLINE_ONLY" -eq 0 ]; then
    LEAN_PATH="$G4_LP" "$LEAN_BIN/lean" "$_f" > "$WORK/v_${_stem}_orig.out" 2> "$WORK/v_${_stem}_orig.err" || _orig_rc=$?
  fi
  LEAN_SYSROOT="$LEAN_PREFIX" LEAN_PATH="$G4_LP" "$BARLINE" "$_f" > "$WORK/v_${_stem}_bar.out" 2> "$WORK/v_${_stem}_bar.err" || _bar_rc=$?

  if [ "$BARLINE_ONLY" -eq 0 ] && [ "$_orig_rc" -ne 0 ]; then
    record_fail "Gate 4 valid $_name: original lean exited $_orig_rc"
    show_tail "$WORK/v_${_stem}_orig.err"
  elif [ "$_bar_rc" -ne 0 ]; then
    record_fail "Gate 4 valid $_name: barline-lean exited $_bar_rc"
    show_tail "$WORK/v_${_stem}_bar.err"
  else
    cat "$WORK/v_${_stem}_bar.out" "$WORK/v_${_stem}_bar.err" > "$WORK/v_${_stem}_bar.all"
    if [ "$BARLINE_ONLY" -eq 1 ]; then
      if grep -q '#print axioms' "$_f"; then
        _bar_cnt="$(count_axiom_lines "$WORK/v_${_stem}_bar.all")"
        extract_axiom_names "$WORK/v_${_stem}_bar.all" > "$WORK/v_${_stem}_bar.ax"
        if [ "${_bar_cnt:-0}" -eq 0 ]; then
          record_fail "Gate 4 valid $_name: missing #print axioms output (bar=$_bar_cnt)"
        elif grep -q 'sorryAx' "$WORK/v_${_stem}_bar.ax"; then
          record_fail "Gate 4 valid $_name: found sorryAx in #print axioms output"
        else
          record_pass "Gate 4 valid $_name (exit 0, axioms checked)"
        fi
      else
        record_pass "Gate 4 valid $_name (exit 0)"
      fi
    else
      cat "$WORK/v_${_stem}_orig.out" "$WORK/v_${_stem}_orig.err" > "$WORK/v_${_stem}_orig.all"
      if grep -q '#print axioms' "$_f"; then
        _orig_cnt="$(count_axiom_lines "$WORK/v_${_stem}_orig.all")"
        _bar_cnt="$(count_axiom_lines "$WORK/v_${_stem}_bar.all")"
        extract_axiom_names "$WORK/v_${_stem}_orig.all" > "$WORK/v_${_stem}_orig.ax"
        extract_axiom_names "$WORK/v_${_stem}_bar.all" > "$WORK/v_${_stem}_bar.ax"
        if [ "${_orig_cnt:-0}" -eq 0 ] || [ "${_bar_cnt:-0}" -eq 0 ]; then
          record_fail "Gate 4 valid $_name: missing #print axioms output (orig=$_orig_cnt, bar=$_bar_cnt)"
        elif cmp -s "$WORK/v_${_stem}_orig.ax" "$WORK/v_${_stem}_bar.ax"; then
          record_pass "Gate 4 valid $_name (exit 0, axiom sets match)"
        else
          record_fail "Gate 4 valid $_name: axiom set mismatch"
          printf '    orig: %s\n' "$(tr '\n' ' ' < "$WORK/v_${_stem}_orig.ax")" >&2
          printf '    bar:  %s\n' "$(tr '\n' ' ' < "$WORK/v_${_stem}_bar.ax")" >&2
        fi
      else
        record_pass "Gate 4 valid $_name (exit 0)"
      fi
    fi
  fi
done

# --run byte-for-byte parity
if [ "$BARLINE_ONLY" -eq 1 ]; then
  _run_bar_rc=0
  LEAN_SYSROOT="$LEAN_PREFIX" "$BARLINE" --run "$ROOT/tests/valid/EvalRunnerMain.lean" > "$WORK/run_bar.out" 2> "$WORK/run_bar.err" || _run_bar_rc=$?
  if [ "$_run_bar_rc" -ne 0 ]; then
    record_fail "Gate 4 --run EvalRunnerMain.lean: barline-lean exited $_run_bar_rc"
    show_tail "$WORK/run_bar.err"
  elif [ -s "$WORK/run_bar.out" ]; then
    record_pass "Gate 4 --run EvalRunnerMain.lean produced output"
  else
    record_fail "Gate 4 --run EvalRunnerMain.lean produced empty stdout"
  fi
else
  _run_orig_rc=0
  _run_bar_rc=0
  "$LEAN_BIN/lean" --run "$ROOT/tests/valid/EvalRunnerMain.lean" > "$WORK/run_orig.out" 2> "$WORK/run_orig.err" || _run_orig_rc=$?
  LEAN_SYSROOT="$LEAN_PREFIX" "$BARLINE" --run "$ROOT/tests/valid/EvalRunnerMain.lean" > "$WORK/run_bar.out" 2> "$WORK/run_bar.err" || _run_bar_rc=$?
  if [ "$_run_orig_rc" -ne 0 ]; then
    record_fail "Gate 4 --run EvalRunnerMain.lean: original lean exited $_run_orig_rc"
    show_tail "$WORK/run_orig.err"
  elif [ "$_run_bar_rc" -ne 0 ]; then
    record_fail "Gate 4 --run EvalRunnerMain.lean: barline-lean exited $_run_bar_rc"
    show_tail "$WORK/run_bar.err"
  elif cmp -s "$WORK/run_orig.out" "$WORK/run_bar.out"; then
    record_pass "Gate 4 --run EvalRunnerMain.lean byte-for-byte stdout match"
  else
    record_fail "Gate 4 --run EvalRunnerMain.lean stdout mismatch"
    printf '    orig: %s\n' "$(cat "$WORK/run_orig.out")" >&2
    printf '    bar:  %s\n' "$(cat "$WORK/run_bar.out")" >&2
  fi
fi

# --json -Dprofiler=true -Dprofiler.threshold=0
_json_rc=0
LEAN_SYSROOT="$LEAN_PREFIX" "$BARLINE" --json -Dprofiler=true -Dprofiler.threshold=0 "$ROOT/tests/valid/TacticsAndOmega.lean" > "$WORK/prof.out" 2> "$WORK/prof.err" || _json_rc=$?
if [ "$_json_rc" -ne 0 ]; then
  record_fail "Gate 4 --json profiler: barline-lean exited $_json_rc"
  show_tail "$WORK/prof.err"
elif validate_json_lines "$WORK/prof.out" 2> "$WORK/prof_val.err"; then
  record_pass "Gate 4 --json -Dprofiler=true TacticsAndOmega.lean valid JSON with severity"
else
  record_fail "Gate 4 --json profiler: invalid or empty JSON stdout"
  show_tail "$WORK/prof_val.err"
fi

# Negative soundness suite: both lean and barline-lean must reject every file
for _f in "$ROOT/tests/invalid"/*.lean; do
  [ -f "$_f" ] || continue
  _name="$(basename "$_f")"
  _stem="$(basename "$_f" .lean)"

  _orig_rc=0
  _bar_rc=0
  if [ "$BARLINE_ONLY" -eq 0 ]; then
    "$LEAN_BIN/lean" "$_f" > "$WORK/i_${_stem}_orig.out" 2> "$WORK/i_${_stem}_orig.err" || _orig_rc=$?
  fi
  LEAN_SYSROOT="$LEAN_PREFIX" "$BARLINE" "$_f" > "$WORK/i_${_stem}_bar.out" 2> "$WORK/i_${_stem}_bar.err" || _bar_rc=$?

  if [ "$BARLINE_ONLY" -eq 0 ] && [ "$_orig_rc" -eq 0 ]; then
    record_fail "Gate 4 invalid $_name: original lean unexpectedly accepted (exit 0)"
  elif [ "$_bar_rc" -eq 0 ]; then
    record_fail "Gate 4 invalid $_name: barline-lean UNSOUNDLY accepted (exit 0)"
  elif [ "$BARLINE_ONLY" -eq 1 ]; then
    record_pass "Gate 4 invalid $_name (rejected: bar=$_bar_rc)"
  else
    record_pass "Gate 4 invalid $_name (rejected: orig=$_orig_rc, bar=$_bar_rc)"
  fi
done

# ---------------------------------------------------------------------------
# Gate 5: leanexport -> barline-lean --export differential check
# ---------------------------------------------------------------------------
if [ "$BARLINE_ONLY" -eq 1 ]; then
  printf '\n=== Gate 5: fixed export kernel checks ===\n'
else
  printf '\n=== Gate 5: leanexport -> barline-lean --export differential check ===\n'

  if [ -x "$LEAN_BIN/leanexport" ]; then
    if [ "$G3B_OK" -eq 1 ]; then
      if PATH="$LEAN_BIN:$PATH" LEAN_PATH="$WORK/interop_b:$LEAN_PREFIX/lib/lean" "$LEAN_BIN/leanexport" OleanConsumer > "$WORK/consumer.ndjson" 2> "$WORK/g5_exp.err" && [ -s "$WORK/consumer.ndjson" ]; then
        if "$BARLINE" --export "$WORK/consumer.ndjson" --permitted-axioms propext,Classical.choice,Quot.sound > "$WORK/g5_bar.out" 2> "$WORK/g5_bar.err"; then
          record_pass "Gate 5: leanexport OleanConsumer -> barline-lean --export"
        else
          record_fail "Gate 5: barline-lean --export rejected consumer.ndjson"
          show_tail "$WORK/g5_bar.err"
        fi
      elif PATH="$LEAN_BIN:$PATH" LEAN_PATH="$WORK/interop_b:$LEAN_PREFIX/lib/lean" "$LEAN_BIN/leanexport" OleanConsumer -- > "$WORK/consumer.ndjson" 2>> "$WORK/g5_exp.err" && [ -s "$WORK/consumer.ndjson" ]; then
        if "$BARLINE" --export "$WORK/consumer.ndjson" --permitted-axioms propext,Classical.choice,Quot.sound > "$WORK/g5_bar.out" 2> "$WORK/g5_bar.err"; then
          record_pass "Gate 5: leanexport OleanConsumer -- -> barline-lean --export"
        else
          record_fail "Gate 5: barline-lean --export rejected consumer.ndjson"
          show_tail "$WORK/g5_bar.err"
        fi
      else
        record_fail "Gate 5: leanexport failed exporting OleanConsumer"
        show_tail "$WORK/g5_exp.err"
      fi
    else
      record_skip "Gate 5: leanexport differential check (skipped: Gate 3b failed)"
    fi
  else
    record_skip "Gate 5: leanexport differential check (not checked: leanexport missing)"
  fi
fi

# Fixed export streams: valid ones must verify, invalid ones must be rejected by the kernel
for _f in "$ROOT/tests/export/valid"/*.ndjson; do
  [ -f "$_f" ] || continue
  _name="$(basename "$_f")"
  if "$BARLINE" --export "$_f" > "$WORK/g5_fix.out" 2>&1; then
    record_pass "Gate 5 export valid $_name"
  else
    record_fail "Gate 5 export valid $_name: barline-lean rejected it"
    show_tail "$WORK/g5_fix.out"
  fi
done
for _f in "$ROOT/tests/export/invalid"/*.ndjson; do
  [ -f "$_f" ] || continue
  _name="$(basename "$_f")"
  if "$BARLINE" --export "$_f" --permitted-axioms propext,Classical.choice,Quot.sound > "$WORK/g5_fix.out" 2>&1; then
    record_fail "Gate 5 export invalid $_name: barline-lean UNSOUNDLY accepted (exit 0)"
  elif grep -q 'export verification failed' "$WORK/g5_fix.out" && ! grep -q 'malformed JSON' "$WORK/g5_fix.out"; then
    record_pass "Gate 5 export invalid $_name (rejected)"
  else
    record_fail "Gate 5 export invalid $_name: failed for another reason than the kernel check"
    show_tail "$WORK/g5_fix.out"
  fi
done

# ---------------------------------------------------------------------------
# Summary
# ---------------------------------------------------------------------------
printf '\n=== Summary ===\n'
printf '%s\n' "$SUMMARY"
printf '\nTotal: PASS=%d  FAIL=%d  SKIP=%d\n' "$PASS" "$FAIL" "$SKIP"

if [ "$FAIL" -ne 0 ]; then
  exit 1
fi
exit 0
