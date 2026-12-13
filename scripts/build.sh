#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
UPSTREAM="${1:?Usage: bash scripts/build.sh /path/to/openai-math}"
PIN=0a7d702ba75db81ba09de7600adeefcd637588c1
MATHLIB=d13f23b723b8a846827a245b89c10fc7d3f11612
test "$(git -C "$UPSTREAM" rev-parse HEAD)" = "$PIN"
cd "$UPSTREAM/lean"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.34.1"
for name in RationalPrime RationalValuation RationalRadical RadicalInvariance SignedRadical PowerArithmetic PowerCollision RationalChartBridge Scaling19 PositiveClosure19 FinalConditional SurfaceGlue CurveNondegenerate TwoPlaceDivisorExport CurveMarks InitialSuffClosure FormsClosure TargetAudit FinalUnconditional; do
  src="$ROOT/R19/$name.lean"
  if [ ! -f "$src" ]; then src="$ROOT/R20/$name.lean"; fi
  test -f "$src"
  test ! -e "$name.lean"
  cp "$src" "$name.lean"
done
cat >> lakefile.lean <<'LEAN'

-- Local JSP-000270 library, added only in the disposable CI checkout.
lean_lib JSP270 where
  roots := #[`RationalPrime, `RationalValuation, `RationalRadical, `RadicalInvariance, `SignedRadical, `PowerArithmetic, `PowerCollision, `RationalChartBridge, `Scaling19, `PositiveClosure19, `FinalConditional, `SurfaceGlue, `CurveNondegenerate, `TwoPlaceDivisorExport, `CurveMarks, `InitialSuffClosure, `FormsClosure, `TargetAudit, `FinalUnconditional]
  globs := #[.one `RationalPrime, .one `RationalValuation, .one `RationalRadical, .one `RadicalInvariance, .one `SignedRadical, .one `PowerArithmetic, .one `PowerCollision, .one `RationalChartBridge, .one `Scaling19, .one `PositiveClosure19, .one `FinalConditional, .one `SurfaceGlue, .one `CurveNondegenerate, .one `TwoPlaceDivisorExport, .one `CurveMarks, .one `InitialSuffClosure, .one `FormsClosure, .one `TargetAudit, .one `FinalUnconditional]
  leanOptions := #[⟨`autoImplicit, true⟩]
LEAN
lean --version
lake update
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$MATHLIB"
lake exe cache get
lake build JSP270 2>&1 | tee "$ROOT/ci-build.log"
lake env lean FinalUnconditional.lean 2>&1 | tee "$ROOT/ci-axioms.log"
python3 "$ROOT/scripts/check_axioms.py" "$ROOT/ci-axioms.log"
