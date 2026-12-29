#!/bin/sh
set -eu
awk '
{sub(/\r$/, "")}
NF!=2 || $2 !~ /^(pass|flag|abstain-within|abstain-outside)$/ {bad=1; next}
FILENAME==ARGV[1] {if ($1 in gold) bad=1; gold[$1]=$2; next}
{if (!($1 in gold) || seen[$1]++) bad=1; got[$1]=$2}
END {
 for (k in gold) {
   if (!(k in got)) bad=1
   if (gold[k]==got[k]) right++; else print "mismatch", k, gold[k], got[k]
   if (gold[k]=="pass" && got[k]=="flag") fp++
   if (gold[k]=="flag") { positives++; if (got[k]=="flag") tp++ }
   if (got[k] ~ /^abstain-/) abstain++
   n++
 }
 if (bad || !n) { print "invalid or incomplete results"; exit 2 }
 printf "matched %d/%d; contradictions detected %d/%d; false alarms %d; abstentions %d\n", right,n,tp,positives,fp,abstain
 if (right!=n) exit 1
}' benchmark/key.tsv "$1"
