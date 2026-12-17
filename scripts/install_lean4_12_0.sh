#!/usr/bin/env bash
set -euo pipefail

LEAN_VERSION="4.12.0"
INSTALL_PREFIX="${LEAN_INSTALL_PREFIX:-$HOME/.local/lean-${LEAN_VERSION}}"
ARCH="$(uname -m)"

# These expected digests come from outside the installation. Computing a
# digest from the same unverified download would not authenticate anything.
require_pin() {
  if [[ ! "$1" =~ ^[0-9a-f]{64}$ ]]; then
    echo "Missing or invalid trusted SHA-256: $2" >&2
    exit 1
  fi
}

check_bytes() {
  local observed
  observed="$(sha256sum < "$1")"
  if [[ "${observed%% *}" != "$2" ]]; then
    echo "SHA-256 mismatch; refusing to use $1" >&2
    exit 1
  fi
}

lean_version_matches() {
  local banner="$1" expected="$2"
  local format='^Lean \(version ([0-9]+\.[0-9]+\.[0-9]+)(, [^()[:space:]][^()[:cntrl:]]*)?\)$'
  # Match the complete version token, not a substring or platform metadata.
  [[ "$banner" =~ $format && "${BASH_REMATCH[1]}" == "$expected" ]]
}

check_lean_version() {
  local executable="$1" banner status=0
  banner="$(LC_ALL=C "$executable" --version)" || status=$?
  if (( status != 0 )); then
    printf 'Pinned Lean version command failed with status %s (expected version %s).\n' "$status" "$LEAN_VERSION" >&2
    return "$status"
  fi
  if ! lean_version_matches "$banner" "$LEAN_VERSION"; then
    printf 'Pinned Lean executable did not report the exact version %s.\n' "$LEAN_VERSION" >&2
    exit 1
  fi
  printf '%s\n' "$banner"
}

require_pin "${FORMALZYM_LEAN_SHA256:-}" FORMALZYM_LEAN_SHA256

if [ -x "${INSTALL_PREFIX}/bin/lean" ]; then
  check_bytes "${INSTALL_PREFIX}/bin/lean" "$FORMALZYM_LEAN_SHA256"
  # These entry points are a minimum presence check, not library authentication.
  for resource in lib/lean/Init.olean lib/lean/Std.olean; do
    path="${INSTALL_PREFIX}/${resource}"
    if [ ! -f "$path" ] || [ ! -r "$path" ] || [ ! -s "$path" ]; then
      printf 'Existing Lean prefix is incomplete: expected readable, nonempty file %s\n' "$path" >&2
      exit 1
    fi
  done
  check_lean_version "${INSTALL_PREFIX}/bin/lean"
  printf 'Existing Lean prefix: executable pin verified, library entry files present, and exact Lean version %s checked. Banner metadata is informational. Library integrity and proof execution are not verified.\n' "$LEAN_VERSION" >&2
  exit 0
fi

require_pin "${FORMALZYM_LEAN_ARCHIVE_SHA256:-}" FORMALZYM_LEAN_ARCHIVE_SHA256
case "${ARCH}" in
  x86_64|amd64)
    ASSET="lean-${LEAN_VERSION}-linux.tar.zst"
    ;;
  aarch64|arm64)
    ASSET="lean-${LEAN_VERSION}-linux_aarch64.tar.zst"
    ;;
  *)
    echo "Unsupported architecture for prebuilt Linux Lean ${LEAN_VERSION}: ${ARCH}" >&2
    exit 1
    ;;
esac

URL="https://github.com/leanprover/lean4/releases/download/v${LEAN_VERSION}/${ASSET}"
TMP_ARCHIVE="$(mktemp "/tmp/${ASSET}.XXXXXX")"
trap 'rm -f "${TMP_ARCHIVE}"' EXIT

mkdir -p "${INSTALL_PREFIX}"
curl -fsSL "${URL}" -o "${TMP_ARCHIVE}"
check_bytes "$TMP_ARCHIVE" "$FORMALZYM_LEAN_ARCHIVE_SHA256"

if command -v unzstd >/dev/null 2>&1; then
  tar --use-compress-program=unzstd -xf "${TMP_ARCHIVE}" -C "${INSTALL_PREFIX}" --strip-components=1
else
  python3 - "${TMP_ARCHIVE}" "${INSTALL_PREFIX}" << 'PYEOF'
import pathlib, sys, tarfile
import zstandard as zstd

archive_path = pathlib.Path(sys.argv[1])
dest_dir = pathlib.Path(sys.argv[2]).resolve()
with archive_path.open("rb") as fh:
    dctx = zstd.ZstdDecompressor()
    with dctx.stream_reader(fh) as reader:
        with tarfile.open(fileobj=reader, mode="r|") as tf:
            for member in tf:
                parts = pathlib.Path(member.name).parts
                if len(parts) <= 1:
                    continue
                rel = pathlib.Path(*parts[1:])
                target = (dest_dir / rel).resolve()
                if not str(target).startswith(str(dest_dir) + "/") and target != dest_dir:
                    raise RuntimeError(f"Unsafe tar member path: {member.name}")
                member.name = str(rel)
                tf.extract(member, path=dest_dir)
PYEOF
fi

check_bytes "${INSTALL_PREFIX}/bin/lean" "$FORMALZYM_LEAN_SHA256"
check_lean_version "${INSTALL_PREFIX}/bin/lean"
