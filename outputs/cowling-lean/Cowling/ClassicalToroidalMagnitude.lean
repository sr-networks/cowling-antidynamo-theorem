module

public import Cowling.ClassicalVacuumPowerMass

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling

/-- This convex positive magnitude has zero slope throughout the range
of the prescribed toroidal wall values. Its comparison with the absolute
value is independent of the size of the threshold. -/
structure ToroidalThresholdMagnitude (a : ℝ) where
  value : ℝ → ℝ
  regular : ContDiff ℝ 2 value
  floor : ∀ s, a ≤ value s
  upper : ∀ s, value s ≤ a+|s|
  controls : ∀ s, |s| ≤ 2*value s
  slope : ∀ s, |deriv value s| ≤ 1
  curvature : ∀ s, 0 ≤ deriv (deriv value) s
  wallSlope : ∀ s, |s| ≤ a → deriv value s = 0

/-- Integrating the smooth transition on the two sides of the threshold
constructs a common test for positive and negative toroidal fields. -/
theorem toroidal_threshold_magnitude {a : ℝ} (ha : 0 < a) : Nonempty (ToroidalThresholdMagnitude a) := by
  obtain ⟨T,hT,hzero,hd,hr⟩ := vacuum_convex_truncation_with_slope ha
  let R := fun s : ℝ => a+T s+T (-s)
  have hR : ContDiff ℝ 2 R := (contDiff_const.add hT).add (hT.comp contDiff_neg)
  have dT (s : ℝ) := (hT.differentiable (by decide) s).hasDerivAt
  have dT' (s : ℝ) := (hT.differentiable_deriv_two s).hasDerivAt
  have first : deriv R = fun s => deriv T s-deriv T (-s) := by
    funext s
    have h := (((dT s).const_add a).add ((dT (-s)).comp s (hasDerivAt_id s).neg)).deriv
    simpa only [R,Pi.add_def,Function.comp_def,id_eq,neg_mul,mul_neg,mul_one,sub_eq_add_neg] using h
  have second (s) : deriv (deriv R) s = deriv (deriv T) s+deriv (deriv T) (-s) := by
    rw [first]
    have h := ((dT' s).sub ((dT' (-s)).comp s (hasDerivAt_id s).neg)).deriv
    simpa only [Pi.sub_def,Function.comp_def,id_eq,mul_neg,mul_one,sub_neg_eq_add] using h
  have absForm (s : ℝ) : R s = a+T |s| := by
    by_cases hs : 0 ≤ s
    · simp [R,abs_of_nonneg hs,(hzero (-s) ((neg_nonpos.mpr hs).trans ha.le)).1]
    · have hn := le_of_lt (lt_of_not_ge hs)
      simp [R,abs_of_nonpos hn,(hzero s (hn.trans ha.le)).1]
  refine ⟨⟨R,hR,?_,?_,?_,?_,?_,?_⟩⟩
  · intro s; rw [absForm]; exact le_add_of_nonneg_right (hr _ (abs_nonneg s)).1
  · intro s; rw [absForm]; exact add_le_add le_rfl (hr _ (abs_nonneg s)).2.1
  · intro s; rw [absForm]
    linarith only [(hr _ (abs_nonneg s)).2.2,(hr _ (abs_nonneg s)).1]
  · intro s; rw [first,abs_le]
    constructor <;> linarith only [(hd s).1,(hd s).2.1,(hd (-s)).1,(hd (-s)).2.1]
  · intro s; rw [second]; exact add_nonneg (hd s).2.2 (hd (-s)).2.2
  · intro s hs; rw [first]; change deriv T s-deriv T (-s) = 0; rw [(hzero s ((le_abs_self s).trans hs)).2,(hzero (-s) ((neg_le_abs s).trans hs)).2,sub_zero]

end Cowling
