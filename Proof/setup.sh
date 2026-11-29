#!/bin/sh
# Run once from the extracted ZIP to build the pinned Lake project.
set -eu
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
root="$(CDPATH= cd -- "$here/.." && pwd)"
cd "$root"
if [ ! -f Zaremsky.lean ]; then
  printf '%s\n' 'Extract the whole archive before running setup.' >&2
  exit 1
fi
if [ ! -f lean-toolchain ] || [ ! -f lakefile.toml ]; then
  printf '%s\n' 'Extract the whole archive, including the root Lake configuration.' >&2
  exit 1
fi
if ! command -v lake >/dev/null 2>&1; then
  printf '%s\n' 'Lake was not found. Install Lean via elan, then rerun this script.' >&2
  exit 1
fi
lake_version="$(lake --version)"
printf '%s\n' "$lake_version"
case "$lake_version" in
  *'Lean version 4.19.0)'*) ;;
  *)
    printf '%s\n' 'Setup needs Lean 4.19.0. If elan has an override for this directory, unset it or rerun with ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0.' >&2
    exit 1
    ;;
esac
if [ ! -f lake-manifest.json ]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
fi
# This list contains one Mathlib module name per line.
# shellcheck disable=SC2046
lake exe cache get $(cat "$here/project/mathlib-imports.txt")
lake build Zaremsky
printf '\nBuild finished. Open this directory in VS Code, or run: lake env lean Zaremsky.lean\n'
