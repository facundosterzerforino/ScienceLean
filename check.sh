#!/bin/sh
set -eu
export LEAN_PATH=/tmp
lean -o /tmp/ScienceLean.olean ScienceLean.lean
lean Tests.lean
lean GraphTests.lean
lean Demo.lean
