#!/bin/sh
# Runs the second programs and compares the output with output.txt. Add "quick" to leave out n = 6 in Question 10.
cd "$(dirname "$0")" || exit 1
T=$(mktemp -d); trap 'rm -r "$T"' EXIT
last=6; [ "$1" = quick ] && last=5
{ python3 -B colourings.py && python3 -B theorem7.py && python3 -B section5.py &&
  c++ -O2 -std=c++17 -o "$T/question10" question10.cpp &&
  for n in $(seq 3 $last); do "$T/question10" "$n" || exit 1; done; } > "$T/out" || { cat "$T/out"; echo FAILED; exit 1; }
cat "$T/out"
if [ $last = 6 ]; then cp output.txt "$T/want"; else grep -v '^n=6' output.txt > "$T/want"; fi
cmp "$T/out" "$T/want" && echo "all second tests passed, output as expected"
