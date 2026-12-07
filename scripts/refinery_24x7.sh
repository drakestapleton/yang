#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# Build and verify the pure seeded-OM-2 Formula & Kernel Refinery + Lean 4 Sealer on Spark.
# Zero C, zero gcc, zero CUDA, zero nvidia.ko, zero custom .ko.
# Respects any active Lean job on cores 0-1 (pins refinery work to cores 2-19, nice 10).
set -eu

MODE="${1:-verify}"
ROUNDS="${2:-20000}"
ROOT=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
REMOTE_DIR="${REMOTE_DIR:-$HOME/workspace/yang-gb10}"
OMEGA_DIR="${OMEGA_DIR:-$HOME/canon/omega-mv}"
OMC_PIN="28fca13d44054e26f78c33d1753fd5c005d08e9144d95985c90bd75b60885072"

echo "=== [1/4] Syncing refinery sources & proofs to spark:$REMOTE_DIR ==="
ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 spark \
  "mkdir -p '$REMOTE_DIR/src' '$REMOTE_DIR/proofs' '$REMOTE_DIR/build' '$REMOTE_DIR/evidence/refinery' '$REMOTE_DIR/scripts'"
COPYFILE_DISABLE=1 tar --exclude='.git' --exclude='._*' --exclude='.DS_Store' -C "$ROOT" -cf - \
  src/refinery_u512.om src/refinery_tracks.om src/refinery_main.om \
  proofs/RefinerySeal.lean \
  scripts/refinery_24x7.sh scripts/refinery_vfio_cutover.sh \
  | ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 spark "tar -C '$REMOTE_DIR' -xf -"

echo "=== [2/4] Compiling pure seeded-OM-2 omega-refinery with pinned omc ==="
ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 spark "set -eu
  got=\$(sha256sum '$OMEGA_DIR/seed/out/omc' | cut -d' ' -f1)
  if [ \"\$got\" != '$OMC_PIN' ]; then
    echo \"FAIL: omc sha256=\$got expected=$OMC_PIN\" >&2
    exit 2
  fi
  {
    printf 'om2\n'
    cat '$REMOTE_DIR/src/refinery_u512.om' '$REMOTE_DIR/src/refinery_tracks.om' '$REMOTE_DIR/src/refinery_main.om'
  } | '$OMEGA_DIR/seed/out/omc' > '$REMOTE_DIR/build/omega-refinery.tmp'
  chmod 755 '$REMOTE_DIR/build/omega-refinery.tmp'
  mv -f '$REMOTE_DIR/build/omega-refinery.tmp' '$REMOTE_DIR/build/omega-refinery'
  ls -la '$REMOTE_DIR/build/omega-refinery'
  sha256sum '$REMOTE_DIR/build/omega-refinery'
  file '$REMOTE_DIR/build/omega-refinery'
"

echo "=== [3/4] Running 4-track 512-bit selftest + Priority #1/#2 hunt (cores 2-19, nice 10) ==="
ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 spark "set -eu
  taskset -c 2-19 nice -n 10 '$REMOTE_DIR/build/omega-refinery' selftest > '$REMOTE_DIR/evidence/refinery/selftest.tsv'
  cat '$REMOTE_DIR/evidence/refinery/selftest.tsv'
  echo '--- Priority #1 (4x4 rank<49) + Priority #2 (ML-KEM 3329) Hunt ---'
  taskset -c 2-19 nice -n 10 '$REMOTE_DIR/build/omega-refinery' hunt '$ROUNDS' > '$REMOTE_DIR/evidence/refinery/hunt.tsv'
  cat '$REMOTE_DIR/evidence/refinery/hunt.tsv'
"

echo "=== [4/4] Sealing winners in Lean 4 (zero sorry, zero native_decide, standard axioms) ==="
ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 spark "set -eu
  export PATH=\"\$HOME/.elan/bin:\$PATH\"
  taskset -c 2-19 nice -n 10 lean '$REMOTE_DIR/proofs/RefinerySeal.lean' > '$REMOTE_DIR/evidence/refinery/lean_seal.log' 2>&1
  cat '$REMOTE_DIR/evidence/refinery/lean_seal.log'
  if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler' '$REMOTE_DIR/evidence/refinery/lean_seal.log' >/dev/null 2>&1; then
    echo 'FAIL: forbidden axiom detected in Lean 4 seal!' >&2
    exit 3
  fi
  echo 'LEAN4_SEAL: PASS (0 sorryAx, 0 native_decide, standard axioms only)'
"

if [ "$MODE" = "daemon" ]; then
  echo "=== Launching 24/7 Refinery daemon loop on spark-b87b (cores 2-19, nice 10) ==="
  ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 spark "set -eu
    cat > '$REMOTE_DIR/scripts/refinery_loop_remote.sh' << 'EOF'
#!/bin/sh
set -eu
REMOTE_DIR="${REMOTE_DIR:-$HOME/workspace/yang-gb10}"
LOG_DIR=\$REMOTE_DIR/evidence/refinery
mkdir -p \"\$LOG_DIR\"
round=1
while :; do
  ts=\$(date -u +%FT%H:%M:%SZ)
  out=\"\$LOG_DIR/wave_\${round}.tsv\"
  if taskset -c 2-19 nice -n 10 \"\$REMOTE_DIR/build/omega-refinery\" hunt 100000 > \"\$out\" 2>&1; then
    if grep -q 'RANK_DROP_HIT' \"\$out\"; then
      echo \"\$ts REFINERY HIT wave=\$round file=\$out\" >> \"\$LOG_DIR/hits.log\"
    fi
    echo \"\$ts wave=\$round status=PASS\" >> \"\$LOG_DIR/daemon.log\"
  else
    echo \"\$ts wave=\$round status=FAIL\" >> \"\$LOG_DIR/daemon.log\"
  fi
  round=\$((round + 1))
  sleep 2
done
EOF
    chmod 755 '$REMOTE_DIR/scripts/refinery_loop_remote.sh'
    setsid -f '$REMOTE_DIR/scripts/refinery_loop_remote.sh' >/tmp/omega-refinery-daemon.log 2>&1 </dev/null
    sleep 1
    pgrep -af refinery_loop_remote.sh
  "
fi
