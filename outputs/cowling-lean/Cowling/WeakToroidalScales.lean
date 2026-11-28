module

public import Cowling.WeakToroidalMass
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

/-- The scale is halved at each successive regularized test. -/
def circulationScale (n : ℕ) : ℝ := (1/2)^n

theorem circulationScale_pos (n : ℕ) : 0 < circulationScale n := by unfold circulationScale; positivity

theorem circulationScale_succ (n : ℕ) : circulationScale (n+1) = circulationScale n/2 := by
  simp [circulationScale,pow_succ,div_eq_mul_inv]

/-- This is the transport error density after division by the regularization scale,
in the angular measure used for the physical circulation. -/
def scaledDrift (h r : ℝ) := h⁻¹*massCurvature h r*r^2

theorem scaledDrift_le_slope_sq {h : ℝ} (hh : 0 < h) (r : ℝ) :
    0 ≤ scaledDrift h r ∧ scaledDrift h r ≤ (massSlope h r)^2 := by
  let S := Real.sqrt (r^2+h^2)
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hs : h ≤ S := by nlinarith only [Real.sq_sqrt (show 0 ≤ r^2+h^2 by positivity),sq_nonneg r,hS,hh]
  change 0 ≤ h⁻¹*(h^2/S^3)*r^2 ∧ h⁻¹*(h^2/S^3)*r^2 ≤ (r/S)^2
  constructor
  · positivity
  · field_simp
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg r)

/-- A scaled transport error is bounded by the decrease of a quantity between
zero and one when the scale is halved. This makes its sum uniform in the number of tests. -/
theorem scaledDrift_halving {h : ℝ} (hh : 0 < h) (r : ℝ) :
    scaledDrift h r ≤ 2*(h/Real.sqrt (r^2+h^2)-(h/2)/Real.sqrt (r^2+(h/2)^2)) := by
  let S := Real.sqrt (r^2+h^2)
  let T := Real.sqrt (r^2+(h/2)^2)
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hT : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hs : S^2 = r^2+h^2 := Real.sq_sqrt (by positivity)
  have ht : T^2 = r^2+(h/2)^2 := Real.sq_sqrt (by positivity)
  have hts : T ≤ S := by nlinarith only [hs,ht,hS,hT,sq_nonneg h]
  have hid : (2*T-S)*(2*T+S) = 3*r^2 := by nlinarith only [hs,ht]
  have heq : 2*(h/S-(h/2)/T) = 3*(h*r^2)/(S*T*(2*T+S)) := by
    have hp : 0 < 2*T+S := by positivity
    field_simp
    nlinarith only [hid]
  change h⁻¹*(h^2/S^3)*r^2 ≤ 2*(h/S-(h/2)/T)
  rw [heq]
  have hsmall : T*(2*T+S) ≤ S*(3*S) :=
    mul_le_mul hts (by linarith) (by positivity) hS.le
  have hp : 0 < S*T*(2*T+S) := by positivity
  have hfrac : h⁻¹*(h^2/S^3)*r^2 = (h*r^2)/S^3 := by field_simp
  rw [hfrac,div_le_div_iff₀ (by positivity) hp]
  nlinarith only [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ h*r^2*S by positivity)]

/-- The sum of all scaled drift errors is bounded by two at every circulation
value, including zero, for any finite number of dyadic regularizations. -/
theorem scaledDrift_sum (n : ℕ) (r : ℝ) : (∑ k ∈ Finset.range n, scaledDrift (circulationScale k) r) ≤ 2 := by
  let w := fun k => circulationScale k / Real.sqrt (r^2+(circulationScale k)^2)
  have hstep k : scaledDrift (circulationScale k) r ≤ 2*(w k-w (k+1)) := by
    dsimp only [w]; rw [circulationScale_succ]
    exact scaledDrift_halving (circulationScale_pos k) r
  have htel : (∑ k ∈ Finset.range n, 2*(w k-w (k+1))) = 2*(w 0-w n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  have h0 : w 0 ≤ 1 := by
    change 1/Real.sqrt (r^2+1^2) ≤ 1
    have hs : 0 < Real.sqrt (r^2+1^2) := Real.sqrt_pos.mpr (by positivity)
    apply (div_le_iff₀ hs).mpr
    nlinarith only [Real.sq_sqrt (show 0 ≤ r^2+1^2 by positivity),sq_nonneg r,hs]
  have hn : 0 ≤ w n := div_nonneg (circulationScale_pos n).le (Real.sqrt_nonneg _)
  exact (Finset.sum_le_sum (fun k _ => hstep k)).trans (htel ▸ (by linarith : 2*(w 0-w n) ≤ 2))

end Cowling.Weak
