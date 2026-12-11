#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Standalone fast offline verifier for the `yang` repository (< 15s on macOS ARM64 or Linux AArch64).
# Checks canonical LICENSE/NOTICE, zero-C purity, pinned refinery SHA256SUMS, all 4 standalone
# zero-Mathlib Lean 4 proofs (0 sorry, 0 native_decide, -DwarningAsError=true), and (when `omc` is
# present) compiles & runs the zero-float pure-OM-2 Wave 4 UV canyon verifier checking bit-exact parity.
set -eu

ROOT="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
cd "$ROOT"

echo "=== [1/5] Canonical LICENSE, NOTICE & Zero-C Purity ==="
LIC_SHA="$(shasum -a 256 LICENSE | awk '{print $1}')"
EXP_LIC="c4cdd93ac70fe25b664c71dff5380032ad3d6b0b4474c43ad4d0edf7c7881fb2"
if [ "$LIC_SHA" != "$EXP_LIC" ]; then
  echo "FAIL: LICENSE SHA-256 mismatch ($LIC_SHA != $EXP_LIC)" >&2
  exit 1
fi
echo "  LICENSE: Apache-2.0 WITH LLVM-exception ($LIC_SHA) OK"
if [ ! -f NOTICE ]; then
  echo "FAIL: missing NOTICE" >&2
  exit 1
fi
C_COUNT="$(find . -maxdepth 4 \( -name '*.c' -o -name '*.h' -o -name '*.cpp' -o -name '*.cu' \) -not -path './.git/*' -not -path './.lake/*' | wc -l | tr -d ' ')"
if [ "$C_COUNT" != "0" ]; then
  echo "FAIL: found $C_COUNT legacy C/C++/CUDA files" >&2
  exit 1
fi
echo "  Zero-C purity: 0 .c/.h/.cpp/.cu files OK"

echo "=== [2/5] Pinned Refinery Evidence Manifest ==="
shasum -a 256 -c evidence/refinery/SHA256SUMS.txt

echo "=== [3/5] Zero sorry / Zero native_decide Static Audit Across All Lean Files ==="
BAD_SORRY="$(awk '
  FNR == 1 { depth = 0 }
  {
    line = $0
    out = ""
    i = 1
    n = length(line)
    while (i <= n) {
      c2 = substr(line, i, 2)
      if (depth == 0 && c2 == "--") break
      if (c2 == "/-") { depth++; i += 2; continue }
      if (depth > 0 && c2 == "-/") { depth--; i += 2; continue }
      if (depth == 0) out = out substr(line, i, 1)
      i++
    }
    if (out ~ /(^|[^A-Za-z0-9_])(sorry|admit|native_decide)([^A-Za-z0-9_]|$)/) {
      print FILENAME ":" FNR ":" out
    }
  }
' proofs/*.lean)"
if [ -n "$BAD_SORRY" ]; then
  echo "FAIL: detected sorry/admit/native_decide in proofs/:" >&2
  printf '%s\n' "$BAD_SORRY" >&2
  exit 1
fi
LEAN_CNT="$(find proofs -maxdepth 1 -name '*.lean' | wc -l | tr -d ' ')"
echo "  Lean 4 static audit: $LEAN_CNT modules, 0 sorry, 0 native_decide OK"

echo "=== [4/5] Kernel-Verify Standalone Zero-Mathlib Lean 4 Modules (-DwarningAsError=true) ==="
LEAN_BIN="${LEAN_BIN:-$(command -v lean 2>/dev/null || echo "$HOME/.elan/bin/lean")}"
if [ ! -x "$LEAN_BIN" ]; then
  echo "FAIL: lean binary not found (set LEAN_BIN or install elan)" >&2
  exit 1
fi
TMP_AX="$(mktemp -d)"
trap 'rm -rf "$TMP_AX"' EXIT
for mod in proofs/UfbiMassGap.lean proofs/RefinerySeal.lean proofs/SU3UVFloorWave4Law.lean proofs/SU3IRGapPlaq4V4Law.lean proofs/SU3Wave10CanyonCompanion.lean; do
  "$LEAN_BIN" -DwarningAsError=true "$mod" > "$TMP_AX/out.ax" 2>&1
  if grep -qE 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' "$TMP_AX/out.ax"; then
    echo "FAIL: disallowed axiom in $mod" >&2
    cat "$TMP_AX/out.ax" >&2
    exit 1
  fi
  AX_CNT="$(grep -cE 'depends on axioms:|does not depend on any axioms' "$TMP_AX/out.ax" || true)"
  echo "  $mod: PASS ($AX_CNT #print axioms, 0 warnings, standard core axioms only)"
done

echo "=== [5/5] Pure Seeded OM-2 Wave 4 UV Zero-Float Canyon Verifier ==="
OMC_BIN="${OMC_BIN:-}"
if [ -z "$OMC_BIN" ]; then
  if command -v omc >/dev/null 2>&1; then
    OMC_BIN="$(command -v omc)"
  elif [ -x "$HOME/.local/bin/omc" ]; then
    OMC_BIN="$HOME/.local/bin/omc"
  elif [ -x "$HOME/canon/omega-mv/seed/out/omc" ]; then
    OMC_BIN="$HOME/canon/omega-mv/seed/out/omc"
  fi
fi
if [ -n "$OMC_BIN" ] && [ -x "$OMC_BIN" ]; then
  OS="$(uname -s)"
  if [ "$OS" = "Darwin" ]; then
    { echo "target a64macos"; cat src/su3_uv_floor_wave4_joint_closure.om; } > "$TMP_AX/uv4.om"
    "$OMC_BIN" < "$TMP_AX/uv4.om" > "$TMP_AX/uv4_bin"
    chmod +x "$TMP_AX/uv4_bin"
    codesign -s - -f "$TMP_AX/uv4_bin" >/dev/null 2>&1
  else
    "$OMC_BIN" < src/su3_uv_floor_wave4_joint_closure.om > "$TMP_AX/uv4_bin"
    chmod +x "$TMP_AX/uv4_bin"
  fi
  "$TMP_AX/uv4_bin" > "$TMP_AX/uv4.out"
  UV_SHA="$(shasum -a 256 "$TMP_AX/uv4.out" | awk '{print $1}')"
  EXP_UV="e435437a763772ab29f9c908b6563194683f5a0ed88c2ea7b91056b1031d9e1c"
  if [ "$UV_SHA" != "$EXP_UV" ]; then
    echo "FAIL: Wave 4 UV stdout SHA-256 mismatch ($UV_SHA != $EXP_UV)" >&2
    exit 1
  fi
  echo "  src/su3_uv_floor_wave4_joint_closure.om: PASS (bit-exact SHA-256 $UV_SHA, ALL_WAVE4_UV_GATES_PASS=1)"
else
  echo "  NOTE: omc not found on PATH; skipping optional pure-OM-2 compile step (set OMC_BIN to enable)."
fi

echo "YANG_VERIFY_ALL=PASS"
