#!/usr/bin/env bash
# replay-three.sh: an extra check, not needed for this release; run it after the build. Before the files in the folders *Parts/ were moved,
# leanchecker stopped with a segmentation fault on the eight files of Library/ named below, because of a fault in Lean (Section 5 of VERIFY.md).
# In milnor-fibres-v1.8 leanchecker passes on the eight files themselves. This script compiles an ordinary copy of each under another module name
# (only the words of the module system are removed; the number of changed lines is printed, and `diff` shows them in .lake/replay-three)
# and runs leanchecker on the copy.
# It ends with "PASS: 8 of 8". The name of this script is older: once there were three files.
set -eu; cd "$(dirname "$0")"; R="$PWD/.lake/replay-three"; mkdir -p "$R/src/Replay" "$R/out/Replay"; i=0
for m in ThirdParty/AlgebraicTopology/Cohomology/UniversalCoefficient ThirdParty/Analysis/Normed/Module/Ball ThirdParty/CategoryTheory/ObjectProperty \
  ThirdParty/JordanCurve MilnorBase/ComplexReflection/Groups MilnorBase/Noncrossing/InvariantTheory MilnorTools/MemFix MilnorTools/PureMinusOne; do
  i=$((i+1)); s="Library/$m.lean"; t="$R/src/Replay/M$i.lean"
  sed -e '/^module[[:space:]]*$/d' -e 's/^public meta import /import /' -e 's/^public import /import /' -e 's/^meta import /import /' -e 's/^import all /import /' -e 's/^@\[expose\] public section/section/' -e 's/^public section/section/' -e 's/^@\[expose\] section/section/' \
    -e 's/^@\[expose\] public noncomputable section/noncomputable section/' -e 's/^public noncomputable section/noncomputable section/' "$s" > "$t"
  diff "$s" "$t" > "$R/M$i.diff" || true; echo "$s: $(grep -c '^[<>]' "$R/M$i.diff") changed diff lines"
  lake env lean -DmaxHeartbeats=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$R/src" -o "$R/out/Replay/M$i.olean" "$t" > "$R/M$i.build.log" 2>&1 || { echo "FAIL compile $s"; exit 1; }
  lake env bash -c "LEAN_PATH=$R/out:\$LEAN_PATH leanchecker Replay.M$i" > "$R/M$i.check.log" 2>&1 || { echo "FAIL $s"; exit 1; }
  echo "PASS $s"
done
echo "PASS: $i of 8"
