#!/usr/bin/env bash
# replay-three.sh: run it after the build. leanchecker stops with a segmentation fault on four copied third-party files. Three of
# them are written in the "module" style. This compiles an ordinary copy of each under another module name (only the module header words
# are removed; the number of changed lines is printed and `diff` shows them in .lake/replay-three) and runs leanchecker on the copy.
# The fourth file, JordanCurve.lean, came with release milnor-fibres-v1.3; its copy has no changed line. The name of this script is older.
set -eu; cd "$(dirname "$0")"; R="$PWD/.lake/replay-three"; mkdir -p "$R/src/Replay" "$R/out/Replay"; i=0
for m in AlgebraicTopology/Cohomology/UniversalCoefficient Analysis/Normed/Module/Ball CategoryTheory/ObjectProperty JordanCurve; do
  i=$((i+1)); s="Library/ThirdParty/$m.lean"; t="$R/src/Replay/M$i.lean"
  sed -e '/^module[[:space:]]*$/d' -e 's/^public meta import /import /' -e 's/^public import /import /' -e 's/^meta import /import /' -e 's/^import all /import /' -e 's/^@\[expose\] public section/section/' -e 's/^public section/section/' -e 's/^@\[expose\] section/section/' "$s" > "$t"
  diff "$s" "$t" > "$R/M$i.diff" || true; echo "$s: $(grep -c '^[<>]' "$R/M$i.diff") changed diff lines"
  lake env lean -DmaxHeartbeats=0 -R "$R/src" -o "$R/out/Replay/M$i.olean" "$t" > "$R/M$i.build.log" 2>&1 || { echo "FAIL compile $s"; exit 1; }
  lake env bash -c "LEAN_PATH=$R/out:\$LEAN_PATH leanchecker Replay.M$i" > "$R/M$i.check.log" 2>&1 || { echo "FAIL $s"; exit 1; }
  echo "PASS $s"
done
