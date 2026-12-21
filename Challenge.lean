module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Three binary tests certify the alignment of four logarithmic spirals

Use real coordinates for angle in radians and log radius. An arm of slope
`k` consists of all points `(t, y)` where `y = k * (t + 2 * π * m)` for
some integer winding `m`. Each probe asks whether at least two of the four
arms meet at its location after the same unknown translation. Equivalently,
the second smallest arm distance at the translated point is exactly zero.

At the reference position, all three specified probes answer yes. Matching
them certifies that the translation preserves the entire score function.
For any two locations a translation outside the period lattice matches
both reference answers, even when one or both answers are no.

The decision concerns agreement with a fixed reference. It does not
identify an arbitrary real shift or allow a positive error tolerance.
-/

@[expose] public section

noncomputable section
namespace ElasticSpiral.Distance
open Real

/-- Index of the winding nearest to the point for a positive slope.
A tie is resolved by the floor convention in the formula. -/
def winding (k t y : ℝ) : ℤ := ⌊(y - k * t + π * k) / (2 * π * k)⌋

/-- Signed vertical offset from the chosen winding. -/
def residual (k t y : ℝ) : ℝ :=
  (y - k * t + π * k) - (2 * π * k) * winding k t y - π * k

/-- Perpendicular distance to the nearest lift of the arm in the
angle and log-radius plane. Each slope used below is positive. -/
def distance (k t y : ℝ) : ℝ := |residual k t y| / √(1 + k^2)

end ElasticSpiral.Distance
end

namespace ElasticSpiral.Crossing

/-- Membership in the spiral of slope `k` after allowing every integer winding. -/
def onArm (k t y : ℝ) : Prop := ∃ m : ℤ, y = k * (t + 2 * Real.pi * m)

/-- Common crossings of the four slopes in the experiment. -/
def allFour (t y : ℝ) : Prop :=
  onArm (1/2) t y ∧ onArm (3/4) t y ∧ onArm 1 t y ∧ onArm (5/4) t y

/-- Shifts by integer multiples of 2π in angle and 30π in log radius. -/
def lattice (t y : ℝ) : Prop :=
  ∃ z w : ℤ, t = 2 * Real.pi * z ∧ y = 2 * Real.pi * 15 * w

end ElasticSpiral.Crossing

noncomputable section
namespace ElasticSpiral.Second
open ElasticSpiral.Distance

/-- The second smallest value, counting ties with multiplicity.
Take the least of the six pairwise maxima. -/
def second (a b c d : ℝ) : ℝ :=
  min (max a b) (min (max a c) (min (max a d)
    (min (max b c) (min (max b d) (max c d)))))

/-- The second smallest distance for slopes 1/2, 3/4, 1 and 5/4. -/
def score (t y : ℝ) : ℝ :=
  second (distance (1/2) t y) (distance (3/4) t y) (distance 1 t y) (distance (5/4) t y)

end ElasticSpiral.Second
end

namespace ElasticSpiral.Recovery
open ElasticSpiral.Second Real
noncomputable section

/-- All three probes at (0, 0), (π, 15π/4) and (0, 2π) give a hit
after we translate their locations by the vector (t, y). -/
def tests (t y : ℝ) : Prop :=
  score t y = 0 ∧ score (t + π) (y + 15*π/4) = 0 ∧ score t (y + 2*π) = 0

/-- A shift preserves the real-valued score at every point in the plane. -/
def period (t y : ℝ) : Prop := ∀ u v : ℝ, score (u+t) (v+y) = score u v

/-- Three hits are equivalent to global preservation of the score. -/
theorem three_iff_period (t y : ℝ) : tests t y ↔ period t y := by
  sorry

end
end ElasticSpiral.Recovery

namespace ElasticSpiral.Limits
open ElasticSpiral.Crossing ElasticSpiral.Recovery ElasticSpiral.Second

/-- Three given tests recognize precisely the lattice. At any two
locations, including repeated locations, some shift off the lattice
reproduces both binary answers of the unshifted pattern. -/
theorem exact_three :
    (∀ t y : ℝ, tests t y ↔ lattice t y) ∧
    (∀ t y u z : ℝ, ∃ a b : ℝ, ¬lattice a b ∧
        (score (t+a) (y+b) = 0 ↔ score t y = 0) ∧
        (score (u+a) (z+b) = 0 ↔ score u z = 0)) := by
  sorry

end ElasticSpiral.Limits
