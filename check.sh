#!/bin/sh
set -eu
export LEAN_PATH=/tmp
lean -o /tmp/ScienceLean.olean ScienceLean.lean
lean Tests.lean
lean GraphTests.lean
lean -o /tmp/Network.olean Network.lean
lean NetworkTests.lean
lean Demo.lean
lean -o /tmp/Language.olean Language.lean
lean LanguageTests.lean
lean --run Main.lean circuit.sci
lean --run Main.lean review sample.txt sample.draft
