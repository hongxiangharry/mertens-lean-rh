#!/usr/bin/env bash
# One-click runner for the Lean 4 formalization of the explicit Mertens lower bound under RH.
# All paths are resolved relative to this repository root.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$REPO_ROOT"

PY="${MERTENS_PYTHON_BIN:-python3}"
LEAN_BIN="${MERTENS_LEAN_BIN:-$(command -v lean || true)}"
DATA_DIR="${MERTENS_DATA_DIR:-$REPO_ROOT/data}"
WORK_DIR="${MERTENS_WORK_DIR:-$REPO_ROOT/work}"
DATA_ARCHIVE="mertens-data-v1.tar.xz"

usage() {
  cat <<'EOF'
Usage: ./run.sh <command> [options]

Commands:
  check-env           Check Python 3, Lean 4.36.0, Mathlib path, and unpacked ./data
  fetch-data [TAG]    Download mertens-data-v1.tar.xz from GitHub Release and unpack to ./data
  check-data          Verify SHA-256 of repo inputs + ./data and verify all 26 Range-3 cells
  dry-run             Run quick Lean preflight + minimal compile smoke test (requires Lean + Mathlib)
  build [args...]     Run full 15-stage Lean verification build from ./data + ./inputs (~744 CPU h)
  resume [args...]    Resume an interrupted build from ./work checkpoints
  verify [args...]    Run fixed-type, axiom, and 13+1 trustLevel=0 kernel replay audit (see --help)
  all [args...]       One-click end-to-end: check-env -> check-data -> build -> verify

Environment variables (optional; defaults are relative to repository root):
  MERTENS_LEAN_BIN           Path to `lean` 4.36.0 binary (default: `lean` on PATH)
  MERTENS_PYTHON_BIN         Path to Python 3 interpreter (stdlib only; default: python3)
  MERTENS_MATHLIB_LEAN_PATH  Colon-separated prebuilt Mathlib (rev fc4f59e5) lib/lean dirs
  MERTENS_MATHLIB_DIR        Alternative: Lake workspace with prebuilt Mathlib (auto-runs `lake env`)
  MERTENS_DATA_DIR           Unpacked Release data directory (default: ./data)
  MERTENS_WORK_DIR           Build/logs output directory (default: ./work)
  MERTENS_BUILD_DIR          Compiled .olean build directory for verify (default: ./work/build)
EOF
}

cmd_check_env() {
  echo "=== Environment Check (relative to $REPO_ROOT) ==="
  echo "Python:   $PY ($("$PY" --version 2>&1 || echo MISSING)) [stdlib only; no FLINT required]"
  if [[ -n "$LEAN_BIN" && ( -x "$LEAN_BIN" || -n "$(command -v "$LEAN_BIN" 2>/dev/null || true)" ) ]]; then
    echo "Lean:     $LEAN_BIN ($("$LEAN_BIN" --version | head -n 1))"
  else
    echo "Lean:     [WARN] lean not found on PATH (set MERTENS_LEAN_BIN for build/verify)"
  fi
  if [[ -n "${MERTENS_MATHLIB_LEAN_PATH:-}" ]]; then
    echo "Mathlib:  MERTENS_MATHLIB_LEAN_PATH is set"
  elif [[ -n "${MERTENS_MATHLIB_DIR:-}" ]]; then
    echo "Mathlib:  MERTENS_MATHLIB_DIR=$MERTENS_MATHLIB_DIR"
  else
    echo "Mathlib:  [WARN] neither MERTENS_MATHLIB_LEAN_PATH nor MERTENS_MATHLIB_DIR is set"
  fi
  if [[ -d "$DATA_DIR" && -f "$DATA_DIR/DATA_SHA256SUMS.txt" ]]; then
    echo "Data dir: $DATA_DIR (unpacked OK)"
  else
    echo "Data dir: [INFO] $DATA_DIR not unpacked yet (run './run.sh fetch-data' or unpack $DATA_ARCHIVE into ./data)"
  fi
}

cmd_fetch_data() {
  local tag="${1:-v1.0.0}"
  local dl_dir="$WORK_DIR/downloads"
  mkdir -p "$dl_dir" "$DATA_DIR"
  if command -v gh >/dev/null 2>&1; then
    echo "Downloading $DATA_ARCHIVE and SHA256SUMS.txt from GitHub Release $tag ..."
    gh release download "$tag" -p "$DATA_ARCHIVE" -p "SHA256SUMS.txt" -D "$dl_dir" --clobber
  elif [[ -n "${MERTENS_RELEASE_URL:-}" ]]; then
    echo "Downloading from $MERTENS_RELEASE_URL ..."
    curl -fL "$MERTENS_RELEASE_URL/$DATA_ARCHIVE" -o "$dl_dir/$DATA_ARCHIVE"
    curl -fL "$MERTENS_RELEASE_URL/SHA256SUMS.txt" -o "$dl_dir/SHA256SUMS.txt"
  else
    echo "ERROR: Install GitHub CLI (gh) or set MERTENS_RELEASE_URL to download $DATA_ARCHIVE." >&2
    exit 1
  fi
  echo "Verifying SHA-256 of $DATA_ARCHIVE ..."
  (cd "$dl_dir" && if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS.txt; else shasum -a 256 -c SHA256SUMS.txt; fi)
  echo "Unpacking $DATA_ARCHIVE -> $DATA_DIR ..."
  tar -xJf "$dl_dir/$DATA_ARCHIVE" -C "$DATA_DIR"
  echo "[OK] Data unpacked into $DATA_DIR"
}

cmd="${1:-help}"
shift || true

case "$cmd" in
  check-env)
    cmd_check_env
    ;;
  fetch-data)
    cmd_fetch_data "${1:-v1.0.0}"
    ;;
  check-data)
    "$PY" -uB "$REPO_ROOT/scripts/verify_data.py" --data-dir "$DATA_DIR" "$@"
    ;;
  dry-run)
    "$PY" -uB "$REPO_ROOT/scripts/build_proof.py" --dry-run
    ;;
  build)
    "$PY" -uB "$REPO_ROOT/scripts/build_proof.py" --mode fresh "$@"
    ;;
  resume)
    "$PY" -uB "$REPO_ROOT/scripts/build_proof.py" --mode resume "$@"
    ;;
  verify)
    "$PY" -uB "$REPO_ROOT/scripts/verify_proof.py" "$@"
    ;;
  all)
    cmd_check_env
    "$PY" -uB "$REPO_ROOT/scripts/verify_data.py" --data-dir "$DATA_DIR"
    "$PY" -uB "$REPO_ROOT/scripts/build_proof.py" --mode fresh "$@"
    ;;
  help|-h|--help)
    usage
    ;;
  *)
    echo "Unknown command: $cmd" >&2
    usage
    exit 2
    ;;
esac
