module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace ElasticSpiral.Distance
open Real

/-- The floor quotient in the nonnegative remainder used by the experiment. -/
def winding (k t y : ℝ) : ℤ := ⌊(y - k * t + π * k) / (2 * π * k)⌋

/-- (a mod b) - πk, using a - b * floor(a/b) for real remainder. -/
def residual (k t y : ℝ) : ℝ :=
  (y - k * t + π * k) - (2 * π * k) * winding k t y - π * k

/-- Single-arm score before the order statistic. -/
def distance (k t y : ℝ) : ℝ := |residual k t y| / √(1 + k^2)

/-- Signed vertical error on a particular winding. -/
def gap (k t y : ℝ) (m : ℤ) : ℝ := y - k * (t + 2 * π * m)

theorem residual_eq_gap (k t y : ℝ) : residual k t y = gap k t y (winding k t y) := by
  unfold residual gap
  ring

theorem residual_range {k t y : ℝ} (hk : 0 < k) :
    -(π * k) ≤ residual k t y ∧ residual k t y < π * k := by
  have p : 0 < 2 * π * k := by positivity
  have h₀ : (winding k t y : ℝ) * (2 * π * k) ≤ y - k * t + π * k :=
    (le_div_iff₀ p).mp (Int.floor_le _)
  have h₁ : y - k * t + π * k < ((winding k t y : ℝ) + 1) * (2 * π * k) :=
    (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
  unfold residual
  constructor <;> linarith only [h₀, h₁]

/-- The floor chooses a closest winding among all integers. -/
theorem nearest {k t y : ℝ} (hk : 0 < k) (m : ℤ) :
    |residual k t y| ≤ |gap k t y m| := by
  obtain ⟨h₀,h₁⟩ := residual_range (t := t) (y := y) hk
  have hb : |residual k t y| ≤ π * k := abs_le.mpr ⟨h₀, h₁.le⟩
  have p : 0 ≤ 2 * π * k := by positivity
  rcases lt_trichotomy m (winding k t y) with h|h|h
  · have hm : (m : ℝ) + 1 ≤ (winding k t y : ℝ) := by
      exact_mod_cast (show m + 1 ≤ winding k t y by omega)
    apply le_trans hb
    apply le_trans _ (le_abs_self _)
    unfold residual at h₀
    unfold gap
    linarith only [h₀, mul_le_mul_of_nonneg_left hm p]
  · rw [h, residual_eq_gap]
  · have hm : (winding k t y : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (show winding k t y + 1 ≤ m by omega)
    apply le_trans hb
    apply le_trans _ (neg_le_abs _)
    unfold residual at h₁
    unfold gap
    linarith only [h₁, mul_le_mul_of_nonneg_left hm p]

theorem distance_nonneg (k t y : ℝ) : 0 ≤ distance k t y :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

theorem distance_eq_zero_iff {k t y : ℝ} (hk : 0 < k) :
    distance k t y = 0 ↔ ∃ m : ℤ, y = k * (t + 2 * π * m) := by
  have p : 0 < √(1+k^2) := by positivity
  unfold distance
  rw [div_eq_zero_iff, or_iff_left (ne_of_gt p), abs_eq_zero]
  constructor
  · intro h
    rw [residual_eq_gap] at h
    exact ⟨winding k t y, sub_eq_zero.mp h⟩
  · rintro ⟨m, hm⟩
    have h := nearest (t := t) (y := y) hk m
    have hzero : gap k t y m = 0 := sub_eq_zero.mpr hm
    rw [hzero, abs_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- Euclidean distance from (t,y) to the point at u on branch m. -/
def pointDistance (k t y : ℝ) (m : ℤ) (u : ℝ) : ℝ :=
  √((u-t)^2 + (k*(u + 2 * π * m)-y)^2)

/-- The angular coordinate of the perpendicular foot on the chosen branch. -/
def foot (k t y : ℝ) : ℝ := t + k * residual k t y / (1+k^2)

theorem distance_sq (k t y : ℝ) :
    (distance k t y)^2 = (residual k t y)^2 / (1+k^2) := by
  unfold distance
  rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]

/-- Orthogonal decomposition into a normal and a tangential displacement. -/
theorem decomposition (k t y : ℝ) (m : ℤ) (u : ℝ) :
    (pointDistance k t y m u)^2 * (1+k^2) =
    (gap k t y m)^2 + ((1+k^2)*(u-t) - k*gap k t y m)^2 := by
  unfold pointDistance gap
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem pointDistance_nonneg (k t y : ℝ) (m : ℤ) (u : ℝ) : 0 ≤ pointDistance k t y m u :=
  Real.sqrt_nonneg _

theorem distance_le_pointDistance {k t y : ℝ} (hk : 0 < k) (m : ℤ) (u : ℝ) :
    distance k t y ≤ pointDistance k t y m u := by
  apply (sq_le_sq₀ (distance_nonneg _ _ _) (pointDistance_nonneg _ _ _ _ _)).mp
  rw [distance_sq, div_le_iff₀ (by positivity), decomposition]
  have h := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (nearest (t := t) (y := y) hk m)
  rw [sq_abs, sq_abs] at h
  exact le_trans h (le_add_of_nonneg_right (sq_nonneg _))

theorem distance_attained (k t y : ℝ) :
    distance k t y = pointDistance k t y (winding k t y) (foot k t y) := by
  apply (sq_eq_sq₀ (distance_nonneg _ _ _) (pointDistance_nonneg _ _ _ _ _)).mp
  rw [distance_sq, div_eq_iff (by positivity), decomposition, ← residual_eq_gap]
  have h : (1+k^2)*(foot k t y-t) = k * residual k t y := by
    unfold foot
    rw [add_sub_cancel_left, mul_div_cancel₀ _ (show (1+k^2) ≠ 0 by positivity)]
  rw [h, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]

/-- The score is precisely the least distance over the entire union of lines. -/
theorem distance_isLeast {k t y : ℝ} (hk : 0 < k) :
    IsLeast {r : ℝ | ∃ m : ℤ, ∃ u : ℝ, r = pointDistance k t y m u} (distance k t y) := by
  refine ⟨⟨_, _, distance_attained k t y⟩, ?_⟩
  rintro r ⟨m, u, rfl⟩
  exact distance_le_pointDistance hk m u

/-- Reflection through the origin does not change a score. -/
private theorem reflected_le {k t y : ℝ} (hk : 0 < k) :
    distance k (-t) (-y) ≤ distance k t y := by
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply le_trans (nearest hk (-(winding k t y)))
  have he : gap k (-t) (-y) (-winding k t y) = -residual k t y := by
    rw [residual_eq_gap]
    unfold gap
    rw [Int.cast_neg]
    ring
  rw [he, abs_neg]

theorem reflected {k t y : ℝ} (hk : 0 < k) :
    distance k (-t) (-y) = distance k t y := by
  apply le_antisymm (reflected_le hk)
  simpa only [neg_neg] using (reflected_le (t := -t) (y := -y) hk)

/-- Translation estimate using the sum of two chosen windings as a candidate. -/
theorem distance_sub_le {k t y u z : ℝ} (hk : 0 < k) :
    distance k t y - distance k u z ≤ distance k (t-u) (y-z) := by
  apply sub_le_iff_le_add'.mpr
  unfold distance
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply le_trans (nearest hk (winding k u z + winding k (t-u) (y-z)))
  have he : gap k t y (winding k u z + winding k (t-u) (y-z)) =
      residual k u z + residual k (t-u) (y-z) := by
    rw [residual_eq_gap, residual_eq_gap]
    unfold gap
    rw [Int.cast_add]
    ring
  rw [he]
  exact abs_add_le _ _

/-- Even across branch jumps the score changes by at most the wrapped
normal component of the perturbation. -/
theorem distance_change {k t y u z : ℝ} (hk : 0 < k) :
    |distance k t y - distance k u z| ≤ distance k (t-u) (y-z) := by
  apply abs_sub_le_iff.mpr
  refine ⟨distance_sub_le hk, ?_⟩
  rw [← reflected hk (t := t-u) (y := y-z), neg_sub, neg_sub]
  exact distance_sub_le hk

/-- Invariance under translation by any point of this arm. -/
theorem distance_translate {k t y s w : ℝ} (hk : 0 < k) (hw : distance k s w = 0) :
    distance k (t+s) (y+w) = distance k t y := by
  have h := distance_change (t := t+s) (u := t) (y := y+w) (z := y) hk
  rw [add_sub_cancel_left, add_sub_cancel_left, hw] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- Changing the representative of an angle by full turns leaves the score unchanged. -/
theorem distance_periodic {k t y : ℝ} (hk : 0 < k) (m : ℤ) :
    distance k (t + 2 * π * m) y = distance k t y := by
  have h : distance k (2 * π * m) 0 = 0 :=
    (distance_eq_zero_iff hk).mpr ⟨-m, by rw [Int.cast_neg]; ring⟩
  simpa only [add_zero] using distance_translate (t := t) (y := y) hk h

/-- Radial repeat in log coordinates for a single slope. -/
theorem distance_radial {k t y : ℝ} (hk : 0 < k) (m : ℤ) :
    distance k t (y + 2 * π * k * m) = distance k t y := by
  have h : distance k 0 (2 * π * k * m) = 0 :=
    (distance_eq_zero_iff hk).mpr ⟨m, by ring⟩
  simpa only [add_zero] using distance_translate (t := t) (y := y) hk h

/-- The single-arm score is 1-Lipschitz in the log-polar chart. -/
theorem distance_lipschitz {k t y u z : ℝ} (hk : 0 < k) :
    |distance k t y - distance k u z| ≤ √((t-u)^2 + (y-z)^2) := by
  apply le_trans (distance_change hk)
  have h := distance_le_pointDistance (t := t-u) (y := y-z) hk 0 0
  simpa only [pointDistance, Int.cast_zero, mul_zero, add_zero, zero_sub, neg_sq] using h


end ElasticSpiral.Distance
end

/-!
# Exact crossings for four logarithmic spirals

Here `t` is an angular coordinate measured from the shared reference angle,
and `y` is a log radius measured from the shared reference log radius. A turn
adds `2 * π` to the angle. Each arm may use a different winding number when
the angle is read modulo a full turn. The observations in this file concern
*exact* membership, not tolerance neighborhoods or nearest-arm rankings.
-/

namespace ElasticSpiral.Crossing

/-- Membership in the spiral of slope `k` after allowing every integer winding. -/
def onArm (k t y : ℝ) : Prop := ∃ m : ℤ, y = k * (t + 2 * Real.pi * m)

/-- Common crossings of the four slopes in the experiment. -/
def allFour (t y : ℝ) : Prop :=
  onArm (1/2) t y ∧ onArm (3/4) t y ∧ onArm 1 t y ∧ onArm (5/4) t y

/-- Exact crossing lattice, where the first coordinate is read modulo one turn. -/
def lattice (t y : ℝ) : Prop :=
  ∃ z w : ℤ, t = 2 * Real.pi * z ∧ y = 2 * Real.pi * 15 * w

/-- The last three windings already determine integer coordinates of the crossing. -/
theorem three_force_lattice {t y : ℝ} (h₁ : onArm (3/4) t y)
    (h₂ : onArm 1 t y) (h₃ : onArm (5/4) t y) : lattice t y := by
  obtain ⟨b, hb⟩ := h₁
  obtain ⟨c, hc⟩ := h₂
  obtain ⟨d, hd⟩ := h₃
  refine ⟨3*b - 4*c, 3*c - b - 2*d, ?_, ?_⟩
  · push_cast
    linear_combination 4 * hb - 4 * hc
  · push_cast
    linear_combination -20 * hb + 45 * hc - 24 * hd

/-- Every lattice point works, with four explicit winding numbers. -/
theorem lattice_forces_four {t y : ℝ} (h : lattice t y) : allFour t y := by
  obtain ⟨z, w, rfl, rfl⟩ := h
  refine ⟨⟨30*w-z, ?_⟩, ⟨20*w-z, ?_⟩, ⟨15*w-z, ?_⟩, ⟨12*w-z, ?_⟩⟩ <;>
    push_cast <;> ring

/-- Four-way crossings occur exactly on the reference ray, at log-radius
offsets that are integer multiples of `30 * π`. -/
theorem allFour_iff_lattice (t y : ℝ) : allFour t y ↔ lattice t y :=
  ⟨fun h => three_force_lattice h.2.1 h.2.2.1 h.2.2.2, lattice_forces_four⟩

/-- Omitting the slope one-half leaves the set of exact common crossings unchanged. -/
theorem omit_half (t y : ℝ) : allFour t y ↔
    onArm (3/4) t y ∧ onArm 1 t y ∧ onArm (5/4) t y :=
  ⟨fun h => h.2, fun h => lattice_forces_four (three_force_lattice h.1 h.2.1 h.2.2)⟩

/-- On a single unwrapped coordinate sheet the shared reference is the only crossing. -/
theorem unwrapped (t y : ℝ) :
    (y = (1/2 : ℝ) * t ∧ y = (3/4 : ℝ) * t ∧ y = t ∧ y = (5/4 : ℝ) * t) ↔
    (t = 0 ∧ y = 0) := by
  constructor
  · rintro ⟨h, _, h', _⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    simp

/-- There is no strictly intermediate four-way crossing on the positive side. -/
theorem no_intermediate {t y : ℝ} (hy : 0 < y) (hy' : y < 30 * Real.pi) :
    ¬ allFour t y := by
  intro h
  obtain ⟨_, w, _, rfl⟩ := (allFour_iff_lattice t y).mp h
  have hw : 0 < (w : ℝ) := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)) hy
  have hw' : 0 < w := by exact_mod_cast hw
  have hw'' : (1 : ℝ) ≤ w := by exact_mod_cast (show (1 : ℤ) ≤ w from hw')
  nlinarith [mul_le_mul_of_nonneg_left hw'' Real.pi_pos.le]

/-- The remaining three slopes are each indispensable. After removing one,
the other three have a spurious crossing inside the first positive gap. -/
theorem indispensable :
    (∃ t y, onArm (1/2) t y ∧ onArm 1 t y ∧ onArm (5/4) t y ∧ ¬ allFour t y) ∧
    (∃ t y, onArm (1/2) t y ∧ onArm (3/4) t y ∧ onArm (5/4) t y ∧ ¬ allFour t y) ∧
    (∃ t y, onArm (1/2) t y ∧ onArm (3/4) t y ∧ onArm 1 t y ∧ ¬ allFour t y) := by
  refine ⟨⟨0, 10 * Real.pi, ⟨10, ?_⟩, ⟨5, ?_⟩, ⟨4, ?_⟩,
      no_intermediate (by positivity) (by linarith [Real.pi_pos])⟩,
    ⟨0, 15 * Real.pi, ⟨15, ?_⟩, ⟨10, ?_⟩, ⟨6, ?_⟩,
      no_intermediate (by positivity) (by linarith [Real.pi_pos])⟩,
    ⟨0, 6 * Real.pi, ⟨6, ?_⟩, ⟨4, ?_⟩, ⟨3, ?_⟩,
      no_intermediate (by positivity) (by linarith [Real.pi_pos])⟩⟩ <;>
    push_cast <;> ring


end ElasticSpiral.Crossing

/-!
# Where the second smallest distance vanishes

A common crossing of every arm is stronger than the experimental criterion.
The second smallest distance is the minimum, over the six unordered pairs,
of the larger distance within the pair. The normal form proved below reduces
its exact zero set to four explicitly parameterized families. This reduction
does not claim to preserve positive scores or near-crossing rankings.
-/

noncomputable section
namespace ElasticSpiral.Second
open ElasticSpiral.Distance ElasticSpiral.Crossing Real

/-- Second smallest of four arguments, counting ties with multiplicity. -/
def second (a b c d : ℝ) : ℝ :=
  min (max a b) (min (max a c) (min (max a d)
    (min (max b c) (min (max b d) (max c d)))))

/-- A threshold is attained by at least two arms exactly when some pair qualifies. -/
theorem second_le (a b c d r : ℝ) : second a b c d ≤ r ↔
    (a ≤ r ∧ b ≤ r) ∨ (a ≤ r ∧ c ≤ r) ∨ (a ≤ r ∧ d ≤ r) ∨
    (b ≤ r ∧ c ≤ r) ∨ (b ≤ r ∧ d ≤ r) ∨ (c ≤ r ∧ d ≤ r) := by
  simp only [second, min_le_iff, max_le_iff]

/-- Second angular/log-radius distance, before negation in the near-ranking score. -/
def score (t y : ℝ) : ℝ :=
  second (distance (1/2) t y) (distance (3/4) t y) (distance 1 t y) (distance (5/4) t y)

/-- All windings in a family with vertical spacing `r` and angular drift `u`
measured in units of one turn. The second integer selects an angle representative. -/
def family (r u t y : ℝ) : Prop :=
  ∃ n b : ℤ, t = 2 * π * (u * n - b) ∧ y = 2 * π * r * n

/-- Given the spacing and drift equations for two distinct slopes, solve the
pair of winding equations exactly in both directions. -/
theorem pair {k l r u : ℝ} (hne : k ≠ l) (hk : k*u = r) (hl : l*(u-1) = r)
    (t y : ℝ) : (onArm k t y ∧ onArm l t y) ↔ family r u t y := by
  constructor
  · rintro ⟨⟨b,hb⟩,⟨d,hd⟩⟩
    have ht : t = 2 * π * (u * ((b-d : ℤ) : ℝ) - b) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hne.symm)
      push_cast
      linear_combination hb - hd + 2 * π * ((b:ℝ) - d) * hk - 2 * π * ((b:ℝ) - d) * hl
    refine ⟨b-d, b, ht, ?_⟩
    rw [hb, ht, ← hk]
    ring
  · rintro ⟨n,b,rfl,rfl⟩
    refine ⟨⟨b, ?_⟩, ⟨b-n, ?_⟩⟩
    · rw [← hk]
      ring
    · rw [← hl]
      push_cast
      ring

private theorem le_iff_eq_of_le {x y : ℝ} (h : x ≤ y) : y ≤ x ↔ y = x :=
  ⟨fun h' => le_antisymm h' h, fun he => he.le⟩

private theorem zero_test {k : ℝ} (hk : 0 < k) (t y : ℝ) :
    distance k t y ≤ 0 ↔ onArm k t y := by
  rw [le_iff_eq_of_le (distance_nonneg k t y)]
  exact distance_eq_zero_iff hk

/-- The order statistic is nonnegative. -/
theorem score_nonneg (t y : ℝ) : 0 ≤ score t y := by
  unfold score second
  repeat' first | apply le_min | apply le_max_of_le_left | exact distance_nonneg _ _ _

/-- Two of the six possible pairs imply a third arm automatically. -/
theorem reduce_pairs (t y : ℝ) : score t y = 0 ↔
    (onArm (1/2) t y ∧ onArm (3/4) t y) ∨
    (onArm (1/2) t y ∧ onArm 1 t y) ∨
    (onArm (1/2) t y ∧ onArm (5/4) t y) ∨
    (onArm (3/4) t y ∧ onArm (5/4) t y) := by
  have hn := score_nonneg t y
  rw [← le_iff_eq_of_le hn, score, second_le,
    zero_test (show (0:ℝ) < 1/2 by norm_num), zero_test (show (0:ℝ) < 3/4 by norm_num),
    zero_test (show (0:ℝ) < 1 by norm_num), zero_test (show (0:ℝ) < 5/4 by norm_num)]
  constructor
  · rintro (h|h|h|⟨⟨b,hb⟩,hc⟩|h|⟨hc,⟨d,hd⟩⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · refine .inr (.inl ⟨?_,hc⟩)
      obtain ⟨c, hc⟩ := hc
      refine ⟨3*b - 2*c, ?_⟩
      push_cast
      linear_combination 2 * hb - hc
    · exact .inr (.inr (.inr h))
    · refine .inr (.inl ⟨?_,hc⟩)
      obtain ⟨c, hc⟩ := hc
      refine ⟨6*c - 5*d, ?_⟩
      push_cast
      linear_combination 3 * hc - 2 * hd
  · rintro (h|h|h|h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr (.inl h))))

/-- Complete zero set of the geometry used for ranking. All four families
are expressed in turns relative to the shared reference. -/
theorem zero_iff (t y : ℝ) : score t y = 0 ↔
    family (3/2) 3 t y ∨ family 1 2 t y ∨ family (5/6) (5/3) t y ∨
    family (15/8) (5/2) t y := by
  rw [reduce_pairs]
  apply or_congr (pair (by norm_num) (by norm_num) (by norm_num) t y)
  apply or_congr (pair (by norm_num) (by norm_num) (by norm_num) t y)
  exact or_congr (pair (by norm_num) (by norm_num) (by norm_num) t y)
    (pair (by norm_num) (by norm_num) (by norm_num) t y)

private theorem family_lb {r u t y : ℝ} (hr : 5/6 ≤ r) (hy : 0 < y)
    (h : family r u t y) : 5*π/3 ≤ y := by
  obtain ⟨n, _, _, rfl⟩ := h
  have hr' : 0 < r := by linarith
  have hn : 0 < (n : ℝ) := by
    by_contra! hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)) hy
  have hn' : 0 < n := by exact_mod_cast hn
  have hn'' : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n from hn')
  calc
    5 * π / 3 = 2 * π * (5/6) * 1 := by ring
    _ ≤ 2 * π * r * n := by gcongr

/-- No two arms meet at any strictly intermediate log radius. -/
theorem first_gap {t y : ℝ} (hy : 0 < y) (hy' : y < 5*π/3) : 0 < score t y := by
  apply lt_of_le_of_ne (score_nonneg t y)
  intro h
  rcases (zero_iff t y).mp h.symm with h|h|h|h <;>
    exact (not_le.mpr hy') (family_lb (by norm_num) hy h)

/-- The lower bound is attained, but this two-arm crossing is not a four-way one. -/
theorem first_crossing : score (4*π/3) (5*π/3) = 0 ∧ ¬ allFour (4*π/3) (5*π/3) := by
  refine ⟨(zero_iff _ _).mpr (.inr (.inr (.inl ?_))),
    no_intermediate (by positivity) (by linarith [pi_pos])⟩
  refine ⟨1, 1, ?_, ?_⟩ <;> push_cast <;> ring


end ElasticSpiral.Second
end

/-!
# Robustness of the experimental second distance

The order statistic inherits the distance bound without any factor of four.
This holds even at ties and when the nearest winding changes.
-/
namespace ElasticSpiral.Stability
open ElasticSpiral.Distance ElasticSpiral.Second Real

private theorem max_shift {a b c d e : ℝ} (h : a ≤ c + e) (g : b ≤ d + e) :
    max a b ≤ max c d + e := by
  rw [← max_add_add_right]; exact max_le_max h g

private theorem min_shift {a b c d e : ℝ} (h : a ≤ c + e) (g : b ≤ d + e) :
    min a b ≤ min c d + e := by
  rw [← min_add_add_right]; exact min_le_min h g

theorem second_shift {a b c d A B C D e : ℝ} (ha : a ≤ A+e) (hb : b ≤ B+e)
    (hc : c ≤ C+e) (hd : d ≤ D+e) : second a b c d ≤ second A B C D + e :=
  min_shift (max_shift ha hb) (min_shift (max_shift ha hc)
    (min_shift (max_shift ha hd) (min_shift (max_shift hb hc)
      (min_shift (max_shift hb hd) (max_shift hc hd)))))

theorem second_stable {a b c d A B C D e : ℝ} (ha : |a-A| ≤ e) (hb : |b-B| ≤ e)
    (hc : |c-C| ≤ e) (hd : |d-D| ≤ e) : |second a b c d - second A B C D| ≤ e := by
  rw [abs_sub_le_iff] at *
  constructor <;> apply sub_le_iff_le_add'.mpr <;> apply second_shift <;> linarith

theorem score_stable (t y u z : ℝ) :
    |score t y - score u z| ≤ √((t-u)^2+(y-z)^2) := by
  unfold score
  apply second_stable <;> apply distance_lipschitz <;> norm_num

theorem score_periodic (t y : ℝ) (m : ℤ) : score (t + 2*π*m) y = score t y := by
  unfold score
  congr 1 <;> apply distance_periodic <;> norm_num

theorem score_radial (t y : ℝ) (m : ℤ) : score t (y + 30*π*m) = score t y := by
  unfold score
  congr 1
  · convert distance_radial (t:=t) (y:=y) (k:=1/2) (by norm_num) (30*m) using 2
    push_cast; ring
  · convert distance_radial (t:=t) (y:=y) (k:=3/4) (by norm_num) (20*m) using 2
    push_cast; ring
  · convert distance_radial (t:=t) (y:=y) (k:=1) (by norm_num) (15*m) using 2
    push_cast; ring
  · convert distance_radial (t:=t) (y:=y) (k:=5/4) (by norm_num) (12*m) using 2
    push_cast; ring

/-- If both samples move by at most e, a strict gap larger than 2e survives. -/
theorem order_preserved {t y u z t' y' u' z' e : ℝ}
    (ha : √((t-t')^2+(y-y')^2) ≤ e) (hb : √((u-u')^2+(z-z')^2) ≤ e)
    (gap : score t y + 2*e < score u z) : score t' y' < score u' z' := by
  have a := (abs_sub_le_iff.mp ((score_stable t y t' y').trans ha)).2
  have b := (abs_sub_le_iff.mp ((score_stable u z u' z').trans hb)).1
  linarith

end ElasticSpiral.Stability

/-!
# Certifying alignment from binary crossing observations

Coordinates t,y are real angle and transformed log-radius. A yes at (u,v)
means that at least two arms meet at (u+t,v+y). Translations differing by
the lattice are indistinguishable. We give three yes tests that recognize
that lattice exactly. This is a reference-recognition problem.
-/
namespace ElasticSpiral.Recovery
open ElasticSpiral.Second ElasticSpiral.Crossing ElasticSpiral.Stability Real
noncomputable section

/-- The observer gets only three bits, all positive at the reference. -/
def tests (t y : ℝ) : Prop :=
  score t y = 0 ∧ score (t + π) (y + 15*π/4) = 0 ∧ score t (y + 2*π) = 0

/-- Global translational symmetry of the full real-valued distance function. -/
def period (t y : ℝ) : Prop := ∀ u v : ℝ, score (u+t) (v+y) = score u v

/-- Preservation of all positive answers, even with no distance information. -/
def preserves (t y : ℝ) : Prop := ∀ u v : ℝ, score u v = 0 → score (u+t) (v+y) = 0

/-- Scale the log-radius so every two-arm crossing has integral height. -/
def ht (y : ℝ) := 12*y/π
def valid (h : ℤ) : Prop := 36 ∣ h ∨ 24 ∣ h ∨ 20 ∣ h ∨ 45 ∣ h

theorem heights {t y : ℝ} (h : score t y = 0) :
    ∃ j : ℤ, ht y = j ∧ valid j := by
  rcases (zero_iff _ _).mp h with ⟨n,_,_,rfl⟩|⟨n,_,_,rfl⟩|⟨n,_,_,rfl⟩|⟨n,_,_,rfl⟩
  · refine ⟨36*n, ?_, Or.inl (dvd_mul_right _ _)⟩
    unfold ht; push_cast; field_simp; ring
  · refine ⟨24*n, ?_, Or.inr (Or.inl (dvd_mul_right _ _))⟩
    unfold ht; push_cast; field_simp; ring
  · refine ⟨20*n, ?_, Or.inr (Or.inr (Or.inl (dvd_mul_right _ _)))⟩
    unfold ht; push_cast; field_simp; ring
  · refine ⟨45*n, ?_, Or.inr (Or.inr (Or.inr (dvd_mul_right _ _)))⟩
    unfold ht; push_cast; field_simp; ring

/-- Any height compatible with all three tests is a multiple of 360. -/
theorem sieve {h : ℤ} (p : valid h) (q : valid (h+45)) (r : valid (h+24)) :
    360 ∣ h := by
  unfold valid at *
  have h1 : 45 ∣ h := by omega
  have h2 : 24 ∣ h+24 := by omega
  omega

private theorem four_height {t y : ℝ} (h : score t y = 0) (w : ℤ) (hy : y = 30*π*w) :
    lattice t y := by
  have hw : ∃ z : ℤ, t = 2*π*z := by
    have single : ∀ (k : ℝ) (r : ℤ), k ≠ 0 → k*r = 15 → onArm k t y → ∃ z : ℤ, t = 2*π*z := by
      rintro k r hk hr ⟨m,hm⟩
      refine ⟨r*w-m, ?_⟩
      apply mul_left_cancel₀ hk
      push_cast
      linear_combination hy - hm - 2*π*(w:ℝ)*hr
    rcases (reduce_pairs _ _).mp h with h|h|h|h
    · exact single _ 30 (by norm_num) (by norm_num) h.1
    · exact single _ 30 (by norm_num) (by norm_num) h.1
    · exact single _ 30 (by norm_num) (by norm_num) h.1
    · exact single _ 20 (by norm_num) (by norm_num) h.1
  obtain ⟨z,hz⟩ := hw
  exact ⟨z,w,hz,by rw [hy]; ring⟩

theorem from_tests {t y : ℝ} (h : tests t y) : lattice t y := by
  obtain ⟨i,hi,vi⟩ := heights h.1
  obtain ⟨j,hj,vj⟩ := heights h.2.1
  obtain ⟨k,hk,vk⟩ := heights h.2.2
  have ej : j = i + 45 := by
    have e : (j:ℝ) = (i:ℝ) + 45 := by
      rw [← hj, ← hi]; unfold ht; field_simp; ring
    exact_mod_cast e
  have ek : k = i + 24 := by
    have e : (k:ℝ) = (i:ℝ) + 24 := by
      rw [← hk, ← hi]; unfold ht; field_simp; ring
    exact_mod_cast e
  subst j; subst k
  obtain ⟨w,hw⟩ := sieve vi vj vk
  apply four_height h.1 w
  rw [hw] at hi
  unfold ht at hi
  push_cast at hi
  field_simp at hi
  linarith

theorem lattice_period {t y : ℝ} (h : lattice t y) : period t y := by
  obtain ⟨m,n,rfl,rfl⟩ := h
  intro u v
  rw [score_periodic, show 2*π*15*(n:ℝ) = 30*π*n by ring, score_radial]

theorem reference : tests 0 0 := by
  simp only [tests,zero_add]
  refine ⟨(zero_iff _ _).mpr (.inl ⟨0,0,?_,?_⟩),
          (zero_iff _ _).mpr (.inr (.inr (.inr ⟨1,2,?_,?_⟩))),
          (zero_iff _ _).mpr (.inr (.inl ⟨1,2,?_,?_⟩))⟩ <;> push_cast <;> ring

theorem preserve_tests {t y : ℝ} (h : preserves t y) : tests t y := by
  obtain ⟨a,b,c⟩ := reference
  refine ⟨by simpa using h _ _ a,?_,?_⟩
  · simpa only [zero_add, add_zero, add_comm] using h _ _ b
  · simpa only [zero_add, add_zero, add_comm] using h _ _ c

/-- Three yes responses recover all four simultaneous memberships. -/
theorem three_iff_lattice (t y : ℝ) : tests t y ↔ lattice t y :=
  ⟨from_tests, fun h => preserve_tests fun u v hu => (lattice_period h u v).trans hu⟩

theorem three_iff_four (t y : ℝ) : tests t y ↔ allFour t y :=
  (three_iff_lattice t y).trans (allFour_iff_lattice t y).symm

theorem three_iff_period (t y : ℝ) : tests t y ↔ period t y :=
  ⟨fun h => lattice_period (from_tests h), fun h => preserve_tests fun u v hu => (h u v).trans hu⟩

theorem binary_iff_period (t y : ℝ) : preserves t y ↔ period t y :=
  ⟨fun h => (three_iff_period t y).mp (preserve_tests h), fun h u v hu => (h u v).trans hu⟩

end
end ElasticSpiral.Recovery

/-!
# Two exact hits never determine the hidden translation

All coordinates are real angle and log-radius offsets. We observe only
that the second distance vanishes at each of two points. Every pair of
hits has another common shift giving hits at both points, outside the
four-arm period lattice. The proof also covers coincident probes.
-/

namespace ElasticSpiral.Two
open ElasticSpiral.Crossing ElasticSpiral.Second Real

/-- The sum of two points on the same wrapped arm stays on the arm. -/
private theorem arm_add {k t y u z : ℝ} (h : onArm k t y) (g : onArm k u z) :
    onArm k (t+u) (y+z) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := g
  refine ⟨m+n, ?_⟩
  rw [hm, hn, Int.cast_add]
  ring

/-- Doubling a hit preserves its two witnessing arms. -/
theorem double_hit {t y : ℝ} (h : score t y = 0) : score (t+t) (y+y) = 0 := by
  rw [reduce_pairs] at h ⊢
  rcases h with h|h|h|h
  · exact .inl ⟨arm_add h.1 h.1, arm_add h.2 h.2⟩
  · exact .inr (.inl ⟨arm_add h.1 h.1, arm_add h.2 h.2⟩)
  · exact .inr (.inr (.inl ⟨arm_add h.1 h.1, arm_add h.2 h.2⟩))
  · exact .inr (.inr (.inr ⟨arm_add h.1 h.1, arm_add h.2 h.2⟩))

/-- The full second-distance function is invariant under point reflection. -/
theorem reflected (t y : ℝ) : score (-t) (-y) = score t y := by
  unfold score
  rw [Distance.reflected (show (0:ℝ) < 1/2 by norm_num),
    Distance.reflected (show (0:ℝ) < 3/4 by norm_num),
    Distance.reflected (show (0:ℝ) < 1 by norm_num),
    Distance.reflected (show (0:ℝ) < 5/4 by norm_num)]

private theorem neg_lattice {t y : ℝ} (h : lattice t y) : lattice (-t) (-y) := by
  obtain ⟨m,n,rfl,rfl⟩ := h
  refine ⟨-m,-n,?_,?_⟩ <;> push_cast <;> ring

private theorem lattice_hit {t y : ℝ} (h : lattice t y) : score t y = 0 := by
  obtain ⟨a,b,_,_⟩ := lattice_forces_four h
  exact (reduce_pairs t y).mpr (.inl ⟨a,b⟩)

/-- A fixed two-arm hit translates any lattice point to another hit. -/
private theorem offset_hit {t y : ℝ} (h : lattice t y) :
    score (t + 4*π/3) (y + 5*π/3) = 0 := by
  obtain ⟨a,_,_,d⟩ := lattice_forces_four h
  apply (reduce_pairs _ _).mpr
  refine .inr (.inr (.inl ⟨arm_add a ?_, arm_add d ?_⟩))
  · exact ⟨1, by push_cast; ring⟩
  · exact ⟨0, by push_cast; ring⟩

/-- A pair of zero readings allows a simultaneous shift outside the period
lattice. If their sum is not a period, reflect and exchange the points.
If it is a period, double one nonperiod point, or translate two period
points to the first positive two-arm crossing. -/
theorem two_insufficient {t y u z : ℝ} (h : score t y = 0) (g : score u z = 0) :
    ∃ a b : ℝ, ¬ lattice a b ∧ score (t+a) (y+b) = 0 ∧ score (u+a) (z+b) = 0 := by
  by_cases hsum : lattice (t+u) (y+z)
  · by_cases ht : lattice t y
    · by_cases hu : lattice u z
      · exact ⟨4*π/3, 5*π/3, fun he => first_crossing.2 (lattice_forces_four he),
          offset_hit ht, offset_hit hu⟩
      · exact ⟨u,z,hu,lattice_hit hsum,double_hit g⟩
    · refine ⟨t,y,ht,double_hit h,?_⟩
      rw [add_comm u t, add_comm z y]
      exact lattice_hit hsum
  · refine ⟨-(t+u),-(y+z),?_,?_,?_⟩
    · intro hp
      exact hsum (by simpa only [neg_neg] using neg_lattice hp)
    · rw [show t + -(t+u) = -u by ring, show y + -(y+z) = -z by ring,
        reflected, g]
    · rw [show u + -(t+u) = -t by ring, show z + -(y+z) = -y by ring,
        reflected, h]


end ElasticSpiral.Two

/-!
# Two binary measurements cannot certify the alignment
This includes mixed answers and two misses, in addition to the two-hit case.
For a hit and a miss, shift within one group of families supporting the hit.
If both candidate shifts spoiled the miss then their difference would be
divisible by a forbidden height step. For two misses use a small perturbation.
-/
namespace ElasticSpiral.Minimal
open ElasticSpiral.Second ElasticSpiral.Crossing ElasticSpiral.Recovery
open ElasticSpiral.Stability Real
noncomputable section

private def step (H : ℝ → ℝ → Prop) (a b : ℝ) : Prop :=
  ∀ t y : ℝ, H (t+a) (y+b) ↔ H t y

private theorem famstep {r u a b : ℝ} (h : family r u a b) :
    step (family r u) a b := by
  obtain ⟨m,c,ha,hb⟩ := h
  intro t y
  constructor
  · rintro ⟨n,d,ht,hy⟩
    refine ⟨n-m,d-c,?_,?_⟩ <;> push_cast
    · linear_combination ht - ha
    · linear_combination hy - hb
  · rintro ⟨n,d,ht,hy⟩
    refine ⟨n+m,d+c,?_,?_⟩ <;> push_cast
    · linear_combination ht + ha
    · linear_combination hy + hb

private def escape (t y u z : ℝ) : Prop :=
  ∃ a b : ℝ, ¬lattice a b ∧ score (t+a) (y+b) = 0 ∧ score (u+a) (z+b) ≠ 0

private theorem notperiod (a : ℝ) {b : ℝ} (hb : 0 < b) (hb' : b < 30*π) :
    ¬lattice a b := fun he => no_intermediate hb hb' (lattice_forces_four he)

private theorem escape_of_step {t y u z a b : ℝ} {H : ℝ → ℝ → Prop} (q : score u z ≠ 0)
    (p : H t y) (good : ∀ x y, H x y → score x y = 0)
    (s : step H a b) (hb : 0 < b) (hb' : b+b < 30*π)
    (d k : ℤ) (ne : ¬d ∣ k) (val : ht b = k)
    (other : ∀ x y, score x y = 0 → ¬H x y → ∃ j : ℤ, ht y = ↑(d*j)) :
    escape t y u z := by
  have p1 := (s _ _).mpr p
  by_cases m : score (u+a) (z+b) = 0
  · have p2 := (s _ _).mpr p1
    refine ⟨a+a,b+b,notperiod _ (by linarith) hb',?_,?_⟩
    · rw [← add_assoc, ← add_assoc]
      exact good _ _ p2
    rw [← add_assoc, ← add_assoc]
    intro h
    have miss : ¬H u z := fun h' => q (good _ _ h')
    have miss1 : ¬H (u+a) (z+b) := fun h' => miss ((s _ _).mp h')
    obtain ⟨i,hi⟩ := other _ _ m miss1
    obtain ⟨j,hj⟩ := other _ _ h (fun h' => miss1 ((s _ _).mp h'))
    have eq : (k:ℝ) = ↑(d*j) - (↑(d*i):ℝ) := by
      rw [← val, ← hj, ← hi]
      unfold ht
      ring
    have e : k = d*j - d*i := by exact_mod_cast eq
    exact ne ⟨j-i,by rw [mul_sub]; exact e⟩
  · exact ⟨a,b,notperiod _ hb (by linarith),good _ _ p1,m⟩

private def AB (t y : ℝ) := family (3/2) 3 t y ∨ family 1 2 t y

private theorem mixed {t y u z : ℝ} (h : score t y = 0) (g : score u z ≠ 0) :
    escape t y u z := by
  have ch : AB t y ∨ family (5/6) (5/3) t y ∨ family (15/8) (5/2) t y := by
    unfold AB
    rw [or_assoc]
    exact (zero_iff _ _).mp h
  rcases ch with p|p|p
  · have s : step AB 0 (6*π) := by
      have s₁ := famstep (show family (3/2) 3 0 (6*π) from
        ⟨2,6,by push_cast; ring,by push_cast; ring⟩)
      have s₂ := famstep (show family 1 2 0 (6*π) from
        ⟨3,6,by push_cast; ring,by push_cast; ring⟩)
      exact fun t y => or_congr (s₁ t y) (s₂ t y)
    have good : ∀ t y, AB t y → score t y = 0 := by
      intro t y hit
      rcases hit with r|r
      · exact (zero_iff _ _).mpr (.inl r)
      · exact (zero_iff _ _).mpr (.inr (.inl r))
    apply escape_of_step g p good s (by positivity) (by linarith [pi_pos]) 5 72
      (by decide) (by unfold ht; push_cast; field_simp; ring)
    intro x w hw nh
    rcases (zero_iff _ _).mp hw with a|a|⟨m,_,_,rfl⟩|⟨m,_,_,rfl⟩
    · exact (nh (.inl a)).elim
    · exact (nh (.inr a)).elim
    · exact ⟨4*m,by unfold ht; push_cast; field_simp; ring⟩
    · exact ⟨9*m,by unfold ht; push_cast; field_simp; ring⟩
  · have s := famstep (show family (5/6) (5/3) (4*π/3) (5*π/3) from
      ⟨1,1,by push_cast; ring,by push_cast; ring⟩)
    apply escape_of_step g p (fun x w r => (zero_iff _ _).mpr (.inr (.inr (.inl r)))) s
      (by positivity) (by linarith [pi_pos]) 3 20 (by decide)
      (by unfold ht; push_cast; field_simp; ring)
    intro x w hw nh
    rcases (zero_iff _ _).mp hw with ⟨m,_,_,rfl⟩|⟨m,_,_,rfl⟩|a|⟨m,_,_,rfl⟩
    · exact ⟨12*m,by unfold ht; push_cast; field_simp⟩
    · exact ⟨8*m,by unfold ht; push_cast; field_simp; ring⟩
    · exact (nh a).elim
    · exact ⟨15*m,by unfold ht; push_cast; field_simp; ring⟩
  · have s := famstep (show family (15/8) (5/2) π (15*π/4) from
      ⟨1,2,by push_cast; ring,by push_cast; ring⟩)
    apply escape_of_step g p (fun x w r => (zero_iff _ _).mpr (.inr (.inr (.inr r)))) s
      (by positivity) (by linarith [pi_pos]) 4 45 (by decide)
      (by unfold ht; push_cast; field_simp; ring)
    intro x w hw nh
    rcases (zero_iff _ _).mp hw with ⟨m,_,_,rfl⟩|⟨m,_,_,rfl⟩|⟨m,_,_,rfl⟩|a
    · exact ⟨9*m,by unfold ht; push_cast; field_simp; ring⟩
    · exact ⟨6*m,by unfold ht; push_cast; field_simp; ring⟩
    · exact ⟨5*m,by unfold ht; push_cast; field_simp; ring⟩
    · exact (nh a).elim

private theorem miss_stays {t y b : ℝ} (hb : 0 < b) (h : b < score t y) :
    score (t+0) (y+b) ≠ 0 := by
  have z := score_stable t y (t+0) (y+b)
  rw [add_zero, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add,
    show y-(y+b) = -b by ring, neg_sq, sqrt_sq hb.le] at z
  intro e
  rw [add_zero] at e
  linarith [(abs_sub_le_iff.mp z).1]

/-- For any two positions, even allowing arbitrary yes/no answers, some
nonperiod shift reproduces both answers. This covers repeated positions. -/
theorem two_bits_fail (t y u z : ℝ) :
    ∃ a b : ℝ, ¬lattice a b ∧ (score (t+a) (y+b) = 0 ↔ score t y = 0) ∧
      (score (u+a) (z+b) = 0 ↔ score u z = 0) := by
  by_cases p : score t y = 0 <;> by_cases q : score u z = 0
  · obtain ⟨a,b,r,v,w⟩ := Two.two_insufficient p q
    exact ⟨a,b,r,iff_of_true v p,iff_of_true w q⟩
  · obtain ⟨a,b,r,v,w⟩ := mixed p q
    exact ⟨a,b,r,iff_of_true v p,iff_of_false w q⟩
  · obtain ⟨a,b,r,v,w⟩ := mixed q p
    exact ⟨a,b,r,iff_of_false w p,iff_of_true v q⟩
  · let b := min π (min (score t y / 2) (score u z / 2))
    have hp := lt_of_le_of_ne (score_nonneg t y) (Ne.symm p)
    have hq := lt_of_le_of_ne (score_nonneg u z) (Ne.symm q)
    have small : 0 < b := by unfold b; positivity
    have h₁ : b ≤ π := min_le_left _ _
    have h₂ : b ≤ score t y / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h₃ : b ≤ score u z / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨0,b,notperiod _ small (by linarith),iff_of_false (miss_stays small (by linarith)) p,
      iff_of_false (miss_stays small (by linarith)) q⟩

end
end ElasticSpiral.Minimal

/-!
# Exact recognition of the reference alignment
The three specified tests suffice. The preceding lower bound covers every
pair of probe locations and all possible patterns of reference answers.
-/
namespace ElasticSpiral.Limits
open ElasticSpiral.Crossing ElasticSpiral.Recovery ElasticSpiral.Second Real

/-- A direct logical statement of the minimum, including arbitrary locations
for the two tests and their actual answers at the reference. -/
theorem exact_three :
    (∀ t y : ℝ, tests t y ↔ lattice t y) ∧
    (∀ t y u z : ℝ, ∃ a b : ℝ, ¬lattice a b ∧
        (score (t+a) (y+b) = 0 ↔ score t y = 0) ∧
        (score (u+a) (z+b) = 0 ↔ score u z = 0)) :=
  ⟨three_iff_lattice, Minimal.two_bits_fail⟩

end ElasticSpiral.Limits
