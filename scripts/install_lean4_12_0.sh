#!/usr/bin/env bash
set -euo pipefail

LEAN_VERSION="4.12.0"
INSTALL_PREFIX="${LEAN_INSTALL_PREFIX:-$HOME/.local/lean-${LEAN_VERSION}}"
ARCH="$(uname -m)"

if [ -x "${INSTALL_PREFIX}/bin/lean" ]; then
  "${INSTALL_PREFIX}/bin/lean" --version
  exit 0
fi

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
curl -fsSL \
  -A 'Mozilla/5.0 (compatible; Google-Agent; +https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)' \
  "${URL}" -o "${TMP_ARCHIVE}"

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

"${INSTALL_PREFIX}/bin/lean" --version
