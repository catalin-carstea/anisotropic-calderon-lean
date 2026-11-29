#!/bin/sh
# Compare the legacy 3D fixture with its pinned upstream source.
# Usage: ./check-challenge.sh [REV]   (default: the pinned challenge)
set -eu

url=https://github.com/l-oksanen/openai-calderon
rev=${1:-d1205fb}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d /tmp/openai-calderon.XXXXXX)
trap 'rm -rf "$tmp"' EXIT

git clone --quiet "$url" "$tmp"
git -C "$tmp" checkout --quiet "$rev"

# Apply the exact module header used by the standalone local challenge.
fixture="$tmp/ComparatorChallenges/AnisotropicCalderon.lean"
awk 'NR == 1 && $0 == "import Mathlib" {
  printf "module\n\npublic import Mathlib\n\n@[expose] public section\n"
  next
}
{ print }' "$fixture" > "$tmp/AnisotropicCalderon.lean"
mv "$tmp/AnisotropicCalderon.lean" "$fixture"

status=0
for path in ComparatorChallenges lean-toolchain; do
  if diff -r "$here/$path" "$tmp/$path"; then
    echo "identical: $path"
  else
    echo "DIFFERS: $path"
    status=1
  fi
done
exit $status
