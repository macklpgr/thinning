#!/bin/sh
# Runs every test and compares the output with output.txt. Add "quick" to leave out the three-minute one.
cd "$(dirname "$0")" || exit 1
T=$(mktemp -d); trap 'rm -r "$T"' EXIT
last=6; [ "$1" = quick ] && last=5
{ python3 -B thinning.py && python3 -B packing.py && python3 -B three.py && c++ -O2 -std=c++17 -o "$T/colours" colours.cpp &&
  for n in $(seq 3 $last); do "$T/colours" $n || exit 1; done; } > "$T/out" || { cat "$T/out"; echo FAILED; exit 1; }
cat "$T/out"
if [ $last = 6 ]; then cmp "$T/out" output.txt; else head -n "$(wc -l < "$T/out")" output.txt | cmp "$T/out" -; fi && echo "all tests passed, output as expected"
