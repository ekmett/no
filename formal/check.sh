#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
files=(
  Kernel.lean Core.lean Scope.lean Stlc.lean StlcUsage.lean Skew.lean Conversion.lean
  Injectivity.lean Modes.lean Coverage.lean CoverageMatrix.lean Schedule.lean ScheduleText.lean Inheritance.lean Transport.lean Worlds.lean Freeze.lean
  Descent.lean Totality.lean RuleTree.lean RuleGround.lean RuleReplay.lean HoasUsage.lean Hoas.lean Adequacy.lean HoasSubstitution.lean HoasSchedule.lean
  HoasQuote.lean HoasTyping.lean HoasPremise.lean EvalScope.lean ScopedPremise.lean Normalized.lean Checker.lean Usage.lean
  Quantitative.lean Modal.lean Chu.lean Levels.lean Lexical.lean Explicit.lean CoreText.lean
  ArithmeticLink.lean ArithmeticText.lean Units.lean Multiplicity.lean GradeSets.lean
  Eliminators.lean EliminatorScope.lean EliminatorStep.lean EliminatorUsage.lean
  Tracked.lean Preservation.lean GradedSubstitution.lean GradedPreservation.lean GradedCut.lean
  Index.lean Indexed.lean IndexedUsage.lean Find.lean Counterexample.lean
  Postfix.lean Footprint.lean CheckEvents.lean EventText.lean UseCount.lean EventTyping.lean IndexTyping.lean IndexEvents.lean EventProof.lean ReadMask.lean Spine.lean Routing.lean Applications.lean
  Separator.lean Stack.lean Selector.lean StackAir.lean StackSignals.lean
  Compact.lean TermLink.lean LinkedText.lean Counters.lean Projection.lean Replay.lean DynamicReplay.lean Bridge.lean
  Montgomery.lean Proth.lean PrimeCheck.lean CandidateMask.lean Candidates.lean Signed.lean SignedPlan.lean SignedText.lean AnswerSupport.lean AnswerOrder.lean
  Limbs.lean Borrow.lean Polynomial.lean Composition.lean Opening.lean Wiring.lean AffineTape.lean
  AffineView.lean BoundaryPlan.lean DeltaTape.lean BoundaryText.lean Residual.lean ResidualSweep.lean DeltaSweep.lean SlotSweep.lean ExactSweep.lean ForwardSweep.lean LiveTape.lean Streaming.lean Air.lean Record.lean Compare.lean CompareLink.lean CompareText.lean
  Encoding.lean Lowering.lean Triangle.lean Link.lean Fingerprint.lean Mask.lean Fri.lean
  Sampling.lean Distance.lean Agreement.lean Proximity.lean Batch.lean Combined.lean
  Extraction.lean SampledTrace.lean Scalar.lean Judgment.lean Certification.lean Source.lean
  SourceText.lean Coset.lean FFT.lean Butterfly.lean InPlace.lean Merkle.lean
  Sudoku.lean Board.lean Perm9.lean BoardText.lean
)
# Direct lean invocations do not emit .olean files for later imports.
# Ask Lake for each checked file's imports, independently of check order.
lake build "${files[@]/%/:deps}"
for file in "${files[@]}"; do
  echo "Checking $file"
  report=$(lake env lean -DwarningAsError=true "$file") || { echo "$report"; exit 1; }
  echo "$report"
  # Each specification prints its principal theorems' transitive assumptions.
  python3 - "$report" <<'PY'
import re
import sys
reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", sys.argv[1])
if not reports and "does not depend on any axioms" not in sys.argv[1]:
    sys.exit("Missing #print axioms report")
for report in reports:
    extra = set(re.split(r",\s*", report)) - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        sys.exit(f"Unexpected axioms: {extra}")
PY
done
