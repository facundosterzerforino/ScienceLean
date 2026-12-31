#!/bin/sh
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
lean -o "$work/Statistics.olean" Statistics.lean
lean -o "$work/Network.olean" Network.lean
lean -o "$work/Bounds.olean" Bounds.lean
lean -o "$work/Conservation.olean" Conservation.lean
lean -o "$work/Laws.olean" Laws.lean
lean -o "$work/Discovery.olean" Discovery.lean
lean -o "$work/Quantities.olean" Quantities.lean
lean -o "$work/Elementary.olean" Elementary.lean
lean -o "$work/Symbolic.olean" Symbolic.lean
lean -o "$work/PaperStats.olean" PaperStats.lean
lean -o "$work/ChiSquare.olean" ChiSquare.lean
lean -o "$work/Paper.olean" Paper.lean
lean -o "$work/Language.olean" Language.lean
if [ "${2:-}" = --series ] && { [ "$1" = audit ] || [ "$1" = prove ]; }; then
  if [ "$#" -ne 3 ]; then printf '%s\n' 'usage: sh science.sh audit|prove --series PAPER.sci' >&2; exit 1; fi
  cp -- "$3" "$work/input.sci"
  # Embed the complete series proof, not the old external cutoff table.
  cp ChiSquare.lean "$work/Series.lean"
  printf '\n' >> "$work/Series.lean"
  lean --run Main.lean -- series-proof "$work/input.sci" >> "$work/Series.lean"
  if [ "$1" = prove ]; then cat "$work/Series.lean"; exit 0; fi
  LEAN_PATH= lean "$work/Series.lean" > "$work/verified" 2>&1 || { cat "$work/verified" >&2; exit 1; }
  n=$(grep -c '^theorem check_' "$work/Series.lean")
  test "$n" -gt 0
  test "$(grep -Ec "^'SeriesEvidence[.]check_[0-9]+' (does not depend on any axioms|depends on axioms: \[propext, Quot[.]sound\])$" "$work/verified")" -eq "$n"
  bands=$(grep -c '^theorem check_.* : Certified ' "$work/Series.lean" || :)
  lean --run Main.lean -- series-report "$work/input.sci"
  printf 'Lean: %s checks; %s series enclosures; no critical tables.\n' "$n" "$bands"
  exit 0
fi
if [ "${1:-}" = audit ]; then
  exact=0
  if [ "${2:-}" = --exact ]; then exact=1; shift; fi
  if [ "$#" -ne 2 ]; then printf '%s\n' 'usage: sh science.sh audit [--exact|--series] PAPER.sci' >&2; exit 1; fi
  # Snapshot once. The proof and the report must see the same bytes.
  cp -- "$2" "$work/input.sci"
  lean --run Main.lean -- prove "$work/input.sci" > "$work/Evidence.lean"
  grep -qx 'namespace AuditCertificate' "$work/Evidence.lean" || { printf '%s\n' 'expected paper audit' >&2; exit 1; }
  LEAN_PATH= lean "$work/Evidence.lean" > "$work/audit.log" || { cat "$work/audit.log" >&2; exit 1; }
  n=$(grep -c '^theorem audit_' "$work/Evidence.lean")
  test "$n" -gt 0
  test "$(grep -c 'AuditCertificate.audit_.*does not depend on any axioms' "$work/audit.log")" -eq "$n"
  if [ "$exact" = 1 ]; then
    lean --run Main.lean -- exact-report "$work/input.sci"
    printf 'Lean: %s exact checks verified; no numerical estimates requested.\n' "$n"
  else
    lean --run Main.lean -- "$work/input.sci"
    printf 'Lean: %s exact checks verified; numeric p estimates not certified.\n' "$n"
  fi
  exit 0
fi
lean --run Main.lean -- "$@"
