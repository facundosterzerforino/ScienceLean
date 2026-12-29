#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.10.0,'
sh check.sh
sh benchmark/test.sh
printf '%s\n' 'Local verification passed.'
