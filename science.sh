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
lean -o "$work/Language.olean" Language.lean
lean --run Main.lean -- "$@"
