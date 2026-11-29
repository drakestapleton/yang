#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# Safe VFIO M2 cutover & 24/7 Refinery launch script for spark-b87b.
# Enforces:
#   1) Zero active SU4SharpL1SOS.lean proof on Spark (refuses to interrupt active Lean work)
#   2) /sys/firmware/efi/efivars mounted ro (never touches UEFI NVRAM or SPI flash)
#   3) Zero nvidia* kernel modules loaded (100% driverless VFIO userspace path)
#   4) Binds 000f:01:00.0 safely via omega-gpu-vfio/scripts/bind_vfio_safe.sh
#   5) Starts persistent `omega-vfio-compute 64 --hold` via setsid -f (zero close() SoC resets)
#   6) Launches the 24/7 pure-OM-2 omega-refinery daemon loop
set -eu

VFIO_DIR="${VFIO_DIR:-$HOME/workspace/omega-gpu-vfio}"
YANG_DIR="${YANG_DIR:-$HOME/workspace/yang-gb10}"

if pgrep -f 'SU4SharpL1SOS\.lean' >/dev/null 2>&1; then
  echo "refinery_vfio_cutover: WAIT — SU4SharpL1SOS.lean is still running; refusing to interrupt." >&2
  exit 10
fi

if ! mount | grep -E '/sys/firmware/efi/efivars .*\bro\b' >/dev/null 2>&1; then
  echo "refinery_vfio_cutover: FAIL — efivarfs is not mounted ro" >&2
  exit 11
fi

if lsmod | grep -E '^nvidia' >/dev/null 2>&1; then
  echo "refinery_vfio_cutover: FAIL — nvidia kernel module loaded; reboot into Omega VFIO IORT Initrd M2 first" >&2
  exit 12
fi

if grep -E '\bdirect$' /sys/kernel/iommu_groups/20/reserved_regions >/dev/null 2>&1; then
  echo "refinery_vfio_cutover: FAIL — stock IORT RMR active; run one-shot grub-reboot into Omega VFIO IORT Initrd M2 first" >&2
  exit 13
fi

echo "=== [1/3] Safe VFIO bind (L1340 disable_idle_d3=1 + empty reset_method) ==="
sh "$VFIO_DIR/scripts/bind_vfio_safe.sh"

echo "=== [2/3] Launching persistent omega-vfio-compute 64 --hold (zero drivers) ==="
if ! pgrep -x omega-vfio-compute >/dev/null 2>&1; then
  setsid -f "$VFIO_DIR/bin/omega-vfio-compute" 64 --hold >/tmp/omega-vfio-hold.log 2>&1 </dev/null
  sleep 12
fi
pgrep -a omega-vfio-compute
grep -E 'OMEGA_VFIO_HOLDER_READY|XID_DELTA|DMESG_FAULTS' /tmp/omega-vfio-hold.log | tail -n 10 || true

echo "=== [3/3] Starting 24/7 pure-OM-2 Formula & Kernel Refinery ==="
setsid -f "$YANG_DIR/scripts/refinery_loop_remote.sh" >/tmp/omega-refinery-daemon.log 2>&1 </dev/null
sleep 1
pgrep -af refinery_loop_remote.sh
echo "REFINERY_VFIO_CUTOVER: PASS (zero nvidia.ko, persistent --hold active, 24/7 refinery running)"
