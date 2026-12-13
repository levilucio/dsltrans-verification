#!/usr/bin/env bash
# Run from any directory using bash lean/verify.sh.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
lake env lean Audit.lean
lake env lean Demo.lean
