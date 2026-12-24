#!/usr/bin/env bash
# Reproduce the dependency tree used for the Lean proofs.
set -euo pipefail
cd "$(dirname "$0")/.."
base=53445a2072f8b02edac1151bc367cc3c4a725463
tree=1919c345e28b9946772db4d9d08aefe52eba94be
dest=vendor/TauCeti
upstream=${TAUCETI_UPSTREAM:-https://github.com/TauCetiProject/TauCeti}
if [[ -e "$dest" ]]; then
  if [[ -d "$dest/.git" && "$(git -C "$dest" write-tree)" == "$tree" ]] &&
     git -C "$dest" diff --quiet && [[ -z "$(git -C "$dest" ls-files --others --exclude-standard)" ]]; then
    echo "Verified Tau Ceti tree $tree"
    exit 0
  fi
  echo "Existing $dest differs from the expected dependency. Left it untouched." >&2
  exit 1
fi
stage=$(mktemp -d vendor/.tauceti.XXXXXXXX)
git init --quiet "$stage"
git -C "$stage" -c core.autocrlf=false fetch --quiet --depth=1 "$upstream" "$base"
git -C "$stage" -c core.autocrlf=false checkout --quiet --detach FETCH_HEAD
git -C "$stage" -c core.autocrlf=false apply --index --whitespace=nowarn ../tauceti.patch
[[ "$(git -C "$stage" write-tree)" == "$tree" ]] || { echo "Unexpected Tau Ceti tree" >&2; exit 1; }
mv "$stage" "$dest"
echo "Verified Tau Ceti tree $tree"
