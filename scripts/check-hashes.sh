#!/usr/bin/env bash
set -euo pipefail
sha256sum --strict --check SHA256SUMS
diff -u <(git ls-files | grep -vx SHA256SUMS | LC_ALL=C sort) <(cut -c67- SHA256SUMS | LC_ALL=C sort)
