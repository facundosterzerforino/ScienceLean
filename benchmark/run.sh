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
for path in benchmark/cases/*.sci; do
  id=${path##*/}
  report=$(lean --run Main.lean -- "$path")
  printf '%s\n' "$report" >&2
  case "$report" in
    *': contradiction under stated premises'*) verdict=flag ;;
    *': consistent under stated premises'*) verdict=pass ;;
    *': within') verdict=abstain-within ;;
    *': outside') verdict=abstain-outside ;;
    *) exit 2 ;;
  esac
  printf '%s\t%s\n' "${id%.sci}" "$verdict"
done
