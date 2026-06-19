#!/usr/bin/env bash

set -euo pipefail

PROJECT_NAME="$2"

mkdir -p "$1"
PROJECT_DIR="$(realpath "$1")"
cd "$PROJECT_DIR"

if [ -f lakefile.toml ] || [ -f lakefile.lean ]; then
    echo "Already a Lean project: $PROJECT_DIR" >&2
    exit 0
fi

echo "Cloning LeanProject template into ${PROJECT_DIR} ..."
git clone --depth=1 https://github.com/leanprover-community/LeanProject "$PROJECT_DIR"
cd "$PROJECT_DIR"

echo "Patching project name to '${PROJECT_NAME}' ..."
sed -i.bak "s/Project/${PROJECT_NAME}/g" lakefile.toml && rm -f lakefile.toml.bak
mv Project "$PROJECT_NAME"
mv Project.lean "${PROJECT_NAME}.lean"
sed -i.bak "s/Project/${PROJECT_NAME}/g" "${PROJECT_NAME}.lean" && rm -f "${PROJECT_NAME}.lean.bak"

if [ -n "${MATHLIB_CACHE:-}" ] && [ -d "$MATHLIB_CACHE" ]; then
    echo "Symlinking shared Mathlib from $MATHLIB_CACHE ..."
    mkdir -p .lake/packages
    ln -sfn "$(realpath "$MATHLIB_CACHE")" .lake/packages/mathlib
fi

echo "Fetching Mathlib cache ..."
lake exe cache get

echo "Building project ..."
lake build

echo "Done."
