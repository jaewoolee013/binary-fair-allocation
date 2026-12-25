#!/bin/sh
# Run from a clean source distribution. Requires Lean 4.24.0, no Mathlib.
set -eu
cd "$(dirname "$0")"
lean --version
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
export LEAN_PATH="$D"
set --
for m in BinaryFairDivision BinaryFair2 CommonSpecification Neutral NeutralExact OneBit Sharp Completion
do
    echo "Checking $m.lean"
    lean -DwarningAsError=true -o "$D/$m.olean" "$m.lean"
    set -- "$@" "$D/$m.olean"
done
lean -DwarningAsError=true --run Replay.lean "$@" \
    @M.both @BinaryFair2.main @BinaryFair2.starter_envy_free \
    @Completion.comparison @Completion.Protocol.characterization \
    @OneBit.Machine.finite_test @OneBit.Machine.classification @Audit.cutoff \
    @Neutral.exact_threshold @Neutral.sparse_threshold @Neutral.disparity \
    @BinaryFairDivision.complete_binary_division
