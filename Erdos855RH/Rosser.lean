import Schoenfeld.Inputs
import RSBounds.Rosser1941

/-!
# Rosser's zero count, without the computational certificates

The same proof as `Schoenfeld.rosserZeroCount` (in `Schoenfeld/Rosser.lean`), restated here so
that this library does not import `Schoenfeld.WithRosser`, whose import closure contains the
`native_decide` certificates `PsiCert` and the three finite ranges.
-/

namespace Erdos855RH

/-- **Rosser's zero count** (Rosser 1941, Theorem 19), proved with no hypothesis. -/
theorem rosserZeroCount : Schoenfeld.RosserZeroCount :=
  fun T hT => TernaryGoldbach.RSBounds.Rosser1941.zero_count_bounds T hT

end Erdos855RH
