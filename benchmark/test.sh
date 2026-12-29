#!/bin/sh
set -eu
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
sh benchmark/run.sh > "$d/out"
sh benchmark/score.sh "$d/out"
while IFS= read -r line; do printf '%s\r\n' "$line"; done < "$d/out" > "$d/crlf"
sh benchmark/score.sh "$d/crlf" >/dev/null
# A changed verdict, incomplete set or duplicate must fail.
for mode in flip missing duplicate; do
  awk -v mode="$mode" 'NR==1 {if(mode=="flip") $2="wrong"; if(mode=="missing") next; if(mode=="duplicate") print} {print}' "$d/out" > "$d/bad"
  if sh benchmark/score.sh "$d/bad" >/dev/null 2>&1; then exit 1; fi
done
