module

public import Cowling.WeakToroidalFlux

@[expose] public section

/-! Angular energy controls the radial cutoff error in the toroidal integration
by parts. All functions may be extended by zero outside the conductor. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Cowling.Weak

/-- This shrinking radial strip has height twice the axial bound. -/
def axisStrip (d R : ℝ) : Set (ℝ × ℝ) := Ioc d (2*d) ×ˢ Icc (-R) R

theorem axisStrip_measurable (d R : ℝ) : MeasurableSet (axisStrip d R) :=
  measurableSet_Ioc.prod measurableSet_Icc

theorem axisStrip_volume {d R : ℝ} (hd : 0 < d) :
    volume (axisStrip d R) = ENNReal.ofReal (2*R*d) := by
  rw [axisStrip, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2*d-d)]
  congr 1
  ring

/-- Angular L² control suffices for the cutoff estimate. The bound uses only the
angular energy inside the shrinking strip, even when it intersects the boundary. -/
theorem toroidal_axis_cutoff_bound {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R)
    {b : ℝ × ℝ → ℝ} (hb : MemLp (fun p : ℝ × ℝ => b p / Real.sqrt p.1) 2 volume) :
    (∫ p in axisStrip d R, |b p|)/d ≤ 2*Real.sqrt R *
      Real.sqrt (∫ p in axisStrip d R, (b p / Real.sqrt p.1)^2) := by
  let S := axisStrip d R
  let μ := (volume : Measure (ℝ × ℝ)).restrict S
  let f := fun p : ℝ × ℝ => |b p / Real.sqrt p.1|
  have hs : MeasurableSet S := axisStrip_measurable _ _
  have hvol : volume S = ENNReal.ofReal (2*R*d) := axisStrip_volume hd
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, hvol]⟩
  have hf : MemLp f 2 μ := hb.norm.restrict S
  have hg : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 μ := memLp_const _
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (f := f) (g := fun _ => (1 : ℝ)) (ae_of_all _ fun _ => abs_nonneg _) (by filter_upwards; norm_num)
    (by simpa using hf) (by simpa using hg)
  have heq : μ.real univ = 2*R*d := by
    simp [μ,measureReal_def,hvol, ENNReal.toReal_ofReal (show 0 ≤ 2*R*d by positivity)]
  simp only [Real.rpow_two, one_pow, integral_const, heq, smul_eq_mul, mul_one,
    ← Real.sqrt_eq_rpow, f, sq_abs] at hcs
  have hfac : ∀ᵐ p ∂μ, |b p| = f p * Real.sqrt p.1 := by
    filter_upwards [ae_restrict_mem hs] with p hp
    have hr : 0 < p.1 := hd.trans hp.1.1
    simp [f,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_ne_zero'.mpr hr]
  have hsmall : ∀ᵐ p ∂μ, Real.sqrt p.1 ≤ Real.sqrt (2*d) := by
    filter_upwards [ae_restrict_mem hs] with p hp using Real.sqrt_le_sqrt hp.1.2
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hbI : Integrable (fun p => |b p|) μ := by
    apply ((hfi.const_mul (Real.sqrt (2*d))).mono' ?_ ?_)
    · exact (hf.aestronglyMeasurable.mul (Real.continuous_sqrt.comp continuous_fst).aestronglyMeasurable).congr
        (hfac.mono (fun _ h => h.symm))
    · filter_upwards [hfac,hsmall] with p hp hq
      rw [Real.norm_eq_abs, abs_abs, hp, mul_comm]
      exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have hle : (∫ p, |b p| ∂μ) ≤ Real.sqrt (2*d)*(∫ p, f p ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hbI (hfi.const_mul _)
    filter_upwards [hfac,hsmall] with p hp hq
    rw [hp,mul_comm]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have hcoef : Real.sqrt (2*d)*Real.sqrt (2*R*d) = 2*Real.sqrt R*d := by
    rw [← Real.sqrt_mul (by positivity), show (2*d)*(2*R*d) = (2*d)^2 * R by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  apply (div_le_iff₀ hd).mpr
  exact hle.trans ((mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)).trans_eq (by
    dsimp only [μ]
    rw [mul_left_comm, mul_assoc, ← mul_assoc 2 R d, hcoef]
    ring))

/-- The cutoff contribution tends to zero along every positive sequence of widths
tending to zero. Finite angular energy is the only field regularity used here. -/
theorem toroidal_axis_cutoff_limit {R : ℝ} (hR : 0 ≤ R) {b : ℝ × ℝ → ℝ}
    (hb : MemLp (fun p : ℝ × ℝ => b p / Real.sqrt p.1) 2 volume)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hlim : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => (∫ p in axisStrip (d n) R, |b p|) / d n) atTop (𝓝 0) := by
  let g := fun p : ℝ × ℝ => (b p / Real.sqrt p.1)^2
  have hg : Integrable g := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mp hb
  have hlim' : Tendsto (fun n => ∫ p in axisStrip (d n) R, g p) atTop (𝓝 0) := by
    simp_rw [← integral_indicator (axisStrip_measurable _ _)]
    rw [← integral_zero (μ := (volume : Measure (ℝ × ℝ))) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence g
      (fun n => hg.aestronglyMeasurable.indicator (axisStrip_measurable _ _)) hg ?_ ?_
    · intro n
      filter_upwards with p
      by_cases hp : p ∈ axisStrip (d n) R
      · simp [hp,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g p from sq_nonneg _)]
      · simp [hp,show 0 ≤ g p from sq_nonneg _]
    · filter_upwards with p
      apply tendsto_const_nhds.congr'
      by_cases hp : 0 < p.1
      · have hlt := hlim.eventually (gt_mem_nhds (show 0 < p.1/2 by positivity))
        filter_upwards [hlt] with n hn
        exact (indicator_of_notMem (fun h => (not_le_of_gt (by linarith : 2*d n < p.1)) h.1.2) _).symm
      · apply Eventually.of_forall
        intro n
        exact (indicator_of_notMem (fun h => hp ((hd n).trans h.1.1)) _).symm
  apply squeeze_zero (fun n => div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (hd n).le)
    (fun n => toroidal_axis_cutoff_bound (hd n) hR hb)
  simpa only [Function.comp_apply, g, Real.sqrt_zero, mul_zero] using
    (tendsto_const_nhds (x := 2*Real.sqrt R)).mul (Real.continuous_sqrt.continuousAt.tendsto.comp hlim')

/-- The cutoff error also vanishes after integration over any finite time interval.
The angular energy only has to be integrable in space and time. -/
theorem toroidal_axis_cutoff_time_limit {τ : Measure ℝ} [IsFiniteMeasure τ] {R : ℝ} (hR : 0 ≤ R)
    {b : ℝ × (ℝ × ℝ) → ℝ} (hm : StronglyMeasurable b)
    (he : Integrable (fun p : ℝ × (ℝ × ℝ) => (b p/Real.sqrt p.2.1)^2) (τ.prod volume))
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hlim : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, (∫ p in axisStrip (d n) R, |b (t,p)|) / d n ∂τ) atTop (𝓝 0) := by
  let E := fun t : ℝ => ∫ p : ℝ × ℝ, (b (t,p)/Real.sqrt p.1)^2
  have hE : Integrable E τ := he.integral_prod_left
  have he0 (t) : 0 ≤ E t := integral_nonneg fun _ => sq_nonneg _
  have hb : ∀ᵐ t ∂τ, MemLp (fun p : ℝ × ℝ => b (t,p) / Real.sqrt p.1) 2 volume := by
    filter_upwards [he.prod_right_ae] with t ht
    have hm' : Measurable (fun p : ℝ × ℝ => b (t,p)/Real.sqrt p.1) :=
      (hm.measurable.comp (measurable_const.prodMk measurable_id)).div
        (Real.continuous_sqrt.measurable.comp measurable_fst)
    exact (memLp_two_iff_integrable_sq hm'.aestronglyMeasurable).2 ht
  have hB : Integrable (fun t => 2*Real.sqrt R*(E t+1)) τ :=
    (hE.add (integrable_const (1 : ℝ))).const_mul _
  rw [← integral_zero (μ := τ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _ ?_ hB ?_ ?_
  · intro n
    have hi := (hm.norm.integral_prod_right' (ν := (volume : Measure (ℝ × ℝ)).restrict (axisStrip (d n) R)))
    exact (hi.measurable.div_const _).aestronglyMeasurable
  · intro n
    filter_upwards [hb,he.prod_right_ae] with t ht hi
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (hd n).le)]
    apply (toroidal_axis_cutoff_bound (hd n) hR ht).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Real.sqrt_le_sqrt (setIntegral_le_integral hi (ae_of_all _ fun p => sq_nonneg _))).trans ?_
    change Real.sqrt (E t) ≤ E t+1
    nlinarith only [Real.sq_sqrt (he0 t),sq_nonneg (Real.sqrt (E t)-1)]
  · filter_upwards [hb] with t ht using toroidal_axis_cutoff_limit hR ht hd hlim

end Cowling.Weak
