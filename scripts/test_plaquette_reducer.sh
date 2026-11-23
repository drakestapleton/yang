#!/usr/bin/env bash
# Check format, moment and boundary failures against an actual archived chain.
set -euo pipefail
cd "$(dirname "$0")/.."
exe=${SPECTRUM_BUILD:-"$PWD/build/spectrum"}/reduce
raw=evidence/plaquette_spectrum/confirmation/raw/T16-chain40.tsv.gz
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
gzip -dc "$raw" > "$tmp/valid"
"$exe" 40 < "$tmp/valid" > "$tmp/summary"
[[ $(wc -l < "$tmp/summary") -eq 9 ]]
reject() {
    local expected=$1 id=$2 rc=0
    "$exe" "$id" < "$tmp/input" > "$tmp/rejected" || rc=$?
    [[ $rc == "$expected" && ! -s "$tmp/rejected" ]] || { echo "expected $expected, got $rc" >&2; exit 1; }
}
cp "$tmp/valid" "$tmp/input"
reject 65 41
for edit in '1s/1024/256/' '2s/^16/8/' '3s/^16\t40\t0\t1/16\t40\t0\t2/' '$d' '$a END'; do
    sed "$edit" "$tmp/valid" > "$tmp/input"
    reject 65 40
done
awk -v OFS='\t' 'NR==2 {$6="4598175219545276416"} {print}' "$tmp/valid" > "$tmp/input"
reject 67 40
awk -v OFS='\t' 'NR==2 {$7="4607182418800017408"} {print}' "$tmp/valid" > "$tmp/input"
reject 67 40
awk -v OFS='\t' 'NR==2 {$7="0"} {print}' "$tmp/valid" > "$tmp/input"
reject 66 40
awk -v OFS='\t' 'NR==2 {$5="9221120237041090560"} {print}' "$tmp/valid" > "$tmp/input"
reject 66 40
awk -v OFS='\t' 'NR==2 {$5="18446744073709551616"} {print}' "$tmp/valid" > "$tmp/input"
reject 65 40
echo 'PASS valid chain and 11 malformed-chain controls'
