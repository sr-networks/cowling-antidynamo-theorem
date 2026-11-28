module

public import Cowling.WeakUnaveragedTime

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

theorem exponential_interval_memLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s T d : ℝ} (hd : 0 ≤ d) {u : ℝ → V} (hu : MemLp u 2 (volume.restrict (Ioc s T))) :
    MemLp (fun r => Real.exp (d*(r-s)) • u r) 2 (volume.restrict (Ioc s T)) := by
  let D := Real.exp (d*(T-s))
  have hw : Continuous (fun r : ℝ => Real.exp (d*(r-s))) := by fun_prop
  apply (hu.norm.const_mul D).mono' (hw.aestronglyMeasurable.smul hu.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  change ‖Real.exp (d*(r-s)) • u r‖ ≤ D*‖u r‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 _) hd)) (norm_nonneg _)

/-- Multiplying an absolutely continuous scalar observation by the integrating factor
removes the constant shift from its equation on every subinterval. -/
theorem exponential_interval_balance {s T d : ℝ} (hT : s ≤ T) {H g : ℝ → ℝ}
    (hH : AbsolutelyContinuousOnInterval H s T)
    (hd : ∀ᵐ r ∂volume.restrict (Ioc s T), HasDerivAt H (g r-d*H r) r)
    {l r : ℝ} (hl : s ≤ l) (hlr : l ≤ r) (hr : r ≤ T) :
    let w := fun t => Real.exp (d*(t-s))
    IntegrableOn (fun t => w t*g t) (Ioc l r) ∧ w r*H r-w l*H l = ∫ t in Ioc l r, w t*g t := by
  let w := fun t => Real.exp (d*(t-s))
  let P := fun t => w t*H t
  have hw : ContDiff ℝ 1 w := by dsimp [w]; fun_prop
  have hw' (t) : HasDerivAt w (d*w t) t := by
    simpa only [w,id_eq,mul_one,mul_comm] using (((hasDerivAt_id t).sub_const s).const_mul d).exp
  have hsub : uIcc l r ⊆ uIcc s T := by rw [uIcc_of_le hlr,uIcc_of_le hT]; exact Icc_subset_Icc hl hr
  have hP : AbsolutelyContinuousOnInterval P s T := hw.contDiffOn.absolutelyContinuousOnInterval.mul hH
  have he : deriv P =ᵐ[volume.restrict (Ioc l r)] fun t => w t*g t := by
    apply ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hl hr) (le_refl volume))
    filter_upwards [hd] with t ht
    exact ((hw' t).mul ht).deriv.trans (by ring)
  have hp := hP.mono hsub
  have heq := hp.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hlr] at heq
  exact ⟨hp.intervalIntegrable_deriv.1.congr he,heq.symm.trans (integral_congr_ae he)⟩

end Cowling.Weak
