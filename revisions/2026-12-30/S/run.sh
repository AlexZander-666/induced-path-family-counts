#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
S=$(pwd -P)
out=$(realpath -m "$1")
pkg=$(realpath -e "$2")
tc=$(realpath -e "$3")
[[ "$out/" != "$S/"* && "$out/" != "$pkg/"* && "$out/" != "$tc/"* ]]
sha256sum -c --strict --quiet SHA256SUMS
mkdir "$out"
mkdir "$out/home"
export HOME="$out/home" LC_ALL=C.UTF-8
/usr/bin/python3 -IB replay.py "$pkg" "$tc" "$out/build" >"$out/replay.log"
/usr/bin/python3 -IB census.py "$out/build" "$out/audit" >"$out/census.log"
/usr/bin/python3 -IB build-check.py "$out"
sha256sum -c --strict --quiet SHA256SUMS
