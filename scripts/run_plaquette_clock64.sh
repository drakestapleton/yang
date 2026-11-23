#!/usr/bin/env bash
# Run on Spark. A completed raw file can be recovered after a reducer or host restart.
set -euo pipefail
cd "$(dirname "$0")/.."
out=${SPECTRUM_BUILD:-"$PWD/build/spectrum"}
export SPECTRUM_BUILD="$out"
dest=${CLOCK64_DATA:-"$PWD/build/clock64"}
mkdir -p "$dest"/{attempts,raw}
exec 9>"$dest/run.lock"
flock -n 9 || { echo 'campaign already running' >&2; exit 1; }
echo "cbc9892d5a99854b9a46a233e55b42960f6613e0f93d9be6840428e189ad9be9  $out/spectrum" | sha256sum -c -
test -x "$out/reduce"

ingest() {
    local log=$1 first=$2 window id file base raw digest
    window=$(awk '$1=="claim"{print $2}' "$log")
    while IFS= read -r raw; do
        id=$(awk 'NR==1 {print $3;exit}' "$raw")
        [[ "$id" =~ ^[0-9]+$ && $id -ge $first && $id -lt $((first+4)) && -n "$window" ]]
        file="T16-chain$id.tsv.gz"
        base="$dest/raw/T16-chain$id"
        digest=$(sha256sum "$raw")
        if [[ -f "$base.receipt" ]]; then
            [[ $(cut -f3 "$base.receipt") == "${digest%% *}" ]] || { echo "conflicting raw chain $id" >&2; return 1; }
            continue
        fi
        "$out/reduce" "$id" < "$raw" > "$base.summary.tmp"
        gzip -nc "$raw" > "$dest/raw/$file.tmp"
        mv "$base.summary.tmp" "$base.summary"
        mv "$dest/raw/$file.tmp" "$dest/raw/$file"
        printf '%s\t%s\t%s\n' "$file" "$window" "${digest%% *}" > "$base.receipt.tmp"
        mv "$base.receipt.tmp" "$base.receipt"
    done < <(sed -n 's/^raw=//p' "$log")
}
# Each successful child writes raw= only after the sampler exits zero with END.
# Replay those entries before deciding which IDs still need GPU time.
shopt -s nullglob
printf '%s\t%s\t%s\n' file window uncompressed_sha256 > "$dest/manifest.tmp"
for ((first=100; first<=160; first+=4)); do
    for log in "$dest/attempts/batch-$first."*; do ingest "$log" "$first"; done
    args=()
    for ((id=first; id<first+4; id++)); do
        receipt="$dest/raw/T16-chain$id.receipt"
        if [[ -f "$receipt" ]]; then
            read -r file window digest < "$receipt"
            actual=$(gzip -dc "$dest/raw/$file" | sha256sum)
            [[ "$file" == "T16-chain$id.tsv.gz" && ${actual%% *} == "$digest" ]]
            gzip -dc "$dest/raw/$file" | "$out/reduce" "$id" | cmp - "$dest/raw/T16-chain$id.summary"
        else
            args+=(16 "$id")
        fi
    done
    if (( ${#args[@]} )); then
        log=$(mktemp "$dest/attempts/batch-$first.XXXXXX")
        echo "queue $(date -u +%s)" > "$log"
        rc=0
        scripts/run_plaquette_spectrum.sh batch 1024 768 48 "${args[@]}" >> "$log" 2>&1 || rc=$?
        ingest "$log" "$first"
        (( rc == 0 )) || exit "$rc"
    fi
    for ((id=first; id<first+4; id++)); do cat "$dest/raw/T16-chain$id.receipt" >> "$dest/manifest.tmp"; done
    echo "verified batch $first; $(date -u +%FT%TZ)"
done
mv "$dest/manifest.tmp" "$dest/manifest.tsv"
# The scheduler's held_s includes setup and release under the exclusive chip lock.
printf 'window\tqueued_epoch\theld_utc\tclosed_utc\toccupied_s\tcomplete_chains\n' > "$dest/leases.tmp"
for log in "$dest"/attempts/*; do
    window=$(awk '$1=="claim"{print $2}' "$log")
    [[ -n "$window" ]] || continue
    w="$HOME/yardsticks/windows/$window"
    queued=$(awk '$1=="queue"{print $2}' "$log")
    held=$(cat "$w/held")
    closed=$(jq -er '.state.utc' "$w/close.json")
    occupied=$(jq -er '.held_s' "$w/close.json")
    count=$(awk -F '\t' -v w="$window" '$2==w{n++} END{print n+0}' "$dest/manifest.tsv")
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$window" "$queued" "$held" "$closed" "$occupied" "$count"
done >> "$dest/leases.tmp"
mv "$dest/leases.tmp" "$dest/leases.tsv"
