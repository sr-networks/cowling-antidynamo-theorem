module

public import Cowling.ClassicalPoloidalCaccioppoli
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling

/-- Integrating a differential energy inequality on a nested time window bounds
both its terminal energy and its accumulated dissipation. The constant depends
on the gap between the starting times through the first inverse power. -/
theorem power_energy_time_window {E J : ℝ → ℝ} {a a' b θ M : ℝ}
    (haa : a < a') (hab : a' ≤ b) (hθ : 0 ≤ θ) (hM : 0 ≤ M)
    (hE : ContinuousOn E (Icc a b)) (hJ : ContinuousOn J (Icc a b))
    (he : ∀ s, 0 ≤ E s) (hj : ∀ s, 0 ≤ J s)
    (hd : ∀ s ∈ Ioo a b, DifferentiableAt ℝ E s)
    (henergy : ∀ s ∈ Ioo a b, deriv E s+θ*J s ≤ M*E s) :
    ∀ c ∈ Icc a' b, E c+θ*(∫ s in a'..c, J s) ≤ ((a'-a)⁻¹+M)*(∫ s in a..b, E s) := by
  have h₀ := haa.le.trans hab
  have hEI := hE.intervalIntegrable_of_Icc (μ := volume) h₀
  have hsub : Icc a a' ⊆ Icc a b := Icc_subset_Icc le_rfl hab
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr haa.le) (hE.mono hsub)
  have mincost : (a'-a)*E s ≤ ∫ x in a..a', E x := by
    have h := intervalIntegral.integral_mono_on (μ := volume) haa.le (f := fun _ => E s) (g := E)
      intervalIntegrable_const ((hE.mono hsub).intervalIntegrable_of_Icc haa.le) (fun x hx => hmin hx)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  have small : E s ≤ (a'-a)⁻¹*(∫ x in a..b, E x) := by
    rw [←div_eq_inv_mul]
    exact (le_div_iff₀ (sub_pos.mpr haa)).mpr ((mul_comm (E s) _).le.trans
      (mincost.trans (intervalIntegral.integral_mono_interval le_rfl haa.le hab (ae_of_all _ he) hEI)))
  intro c hc
  have hsc := hs.2.trans hc.1
  have hshort : Icc s c ⊆ Icc a b := Icc_subset_Icc hs.1 hc.2
  have hsJ := ((hJ.mono hshort).intervalIntegrable_of_Icc (μ := volume) hsc)
  have hsE := ((hE.mono hshort).intervalIntegrable_of_Icc (μ := volume) hsc)
  have hdiff := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := E) (g' := deriv E)
    (φ := fun x => M*E x-θ*J x) hsc (hE.mono hshort)
    (fun x hx => (hd x ⟨hs.1.trans_lt hx.1,hx.2.trans_le hc.2⟩).hasDerivAt.hasDerivWithinAt)
    ((((continuousOn_const.mul hE).sub (continuousOn_const.mul hJ)).mono hshort).integrableOn_compact isCompact_Icc)
    (fun x hx => by linarith only [henergy x ⟨hs.1.trans_lt hx.1,hx.2.trans_le hc.2⟩])
  rw [intervalIntegral.integral_sub (hsE.const_mul M) (hsJ.const_mul θ),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hdiff
  have hbulk := intervalIntegral.integral_mono_interval hs.1 hsc hc.2 (ae_of_all _ he) hEI
  have hcost := intervalIntegral.integral_mono_interval hs.2 hc.1 le_rfl (ae_of_all _ hj) hsJ
  linarith only [hdiff,small,mul_le_mul_of_nonneg_left hbulk hM,mul_le_mul_of_nonneg_left hcost hθ]

end Cowling
