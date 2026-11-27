module

public import Cowling.WeakGraph
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

/-! Forward time averages provide admissible tests and an exact regularized energy
identity for weak solutions with merely measurable coefficients. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Cowling.Weak

/-- The forward time average is the integral of a field over a window of length h,
divided by that length. The theorems using it assume h is positive. -/
def timeMean (h : ℝ) (f : ℝ → Field) (t : ℝ) : Field :=
  h⁻¹ • ∫ r in t..t+h, f r

theorem timeMean_eq_average {h : ℝ} (hh : 0 < h) (f : ℝ → Field) (t : ℝ) :
    timeMean h f t = ⨍ r in Icc t (t+h), f r := by
  have he : t ≤ t+h := by linarith
  rw [timeMean, setAverage_eq, Real.volume_real_Icc_of_le he, add_sub_cancel_left,
    intervalIntegral.integral_of_le he, integral_Icc_eq_integral_Ioc]

/-- The derivative of the averaged magnetic field is a difference quotient of the
original energy-continuous trajectory. Its existence requires no time derivative of the coefficients. -/
theorem timeMean_hasDerivAt {B : ℝ → Field} (hc : ContinuousOn B (Ici 0))
    {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    HasDerivAt (timeMean h B) (h⁻¹ • (B (t+h) - B t)) t := by
  have hpos : 0 < t+h := by linarith
  have he : t ≤ t+h := by linarith
  have hopen : ContinuousOn B (Ioi 0) := hc.mono Ioi_subset_Ici_self
  have hi : IntervalIntegrable B volume t (t+h) :=
    (hc.mono (show uIcc t (t+h) ⊆ Ici 0 by
      rw [uIcc_of_le he]; intro x hx; exact ht.le.trans hx.1)).intervalIntegrable
  have hfd := intervalIntegral.integral_hasFDerivAt hi
    (hopen.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hopen.stronglyMeasurableAtFilter isOpen_Ioi (t+h) hpos)
    (hopen.continuousAt (isOpen_Ioi.mem_nhds ht))
    (hopen.continuousAt (isOpen_Ioi.mem_nhds hpos))
  have hp : HasDerivAt (fun s : ℝ => (s,s+h)) (1,1) t :=
    HasDerivAt.prodMk (hasDerivAt_id' t) ((hasDerivAt_id' t).add_const h)
  have hd : HasDerivAt (fun s => ∫ r in s..s+h, B r) (B (t+h) - B t) t := by
    simpa [Function.comp_def] using hfd.comp_hasDerivAt (f := fun s : ℝ => (s,s+h)) t hp
  change HasDerivAt (h⁻¹ • fun s => ∫ r in s..s+h, B r) _ t
  exact hd.const_smul h⁻¹

/-- The exact chain rule for the averaged magnetic energy pairs the electromotive
field with the averaged physical current. It holds at every positive time and on
every positive-length time window of every finite-energy weak solution. -/
theorem timeMean_energy_chain {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    HasDerivAt (fun s => ‖timeMean h B s‖^2)
      (2 * h⁻¹ * ∫ r in Ioc t (t+h), emfPair G c B J (timeMean h J t) r) t := by
  have hlt : t < t+h := by linarith
  have hg : CurlGraph G (timeMean h B t) (timeMean h J t) := by
    rw [timeMean_eq_average hh, timeMean_eq_average hh]
    exact time_average_curlGraph sol ht.le hlt
  have he := (sol.faraday _ _ hg t (t+h) ht.le hlt.le).2
  have hd := (timeMean_hasDerivAt sol.continuous hh ht).norm_sq
  rw [real_inner_smul_right, inner_sub_right, real_inner_comm (B (t+h)) (timeMean h B t),
    real_inner_comm (B t) (timeMean h B t), he, ← mul_assoc] at hd
  exact hd

/-- Shrinking forward averages recover the original magnetic field in the physical
L² norm at every nonnegative time, including zero. -/
theorem timeMean_tendsto {B : ℝ → Field} (hc : ContinuousOn B (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun h => timeMean h B t) (𝓝[>] 0) (𝓝 (B t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.mp (hc t ht) (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with h hh hlt
  have hh' : 0 < h := hh
  have hst : t < t+h := by linarith
  rw [timeMean_eq_average hh']
  have hI : Icc t (t+h) ⊆ Ici 0 := fun _ hr => ht.trans hr.1
  have hi : IntegrableOn B (Icc t (t+h)) volume := (hc.mono hI).integrableOn_Icc
  have ha : ∀ᵐ r ∂volume.restrict (Icc t (t+h)), B r ∈ Metric.closedBall (B t) (ε/2) := by
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro r hr
    apply le_of_lt (hdist (hI hr) ?_)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith only [hr.2, hlt]
  have h0 : volume (Icc t (t+h)) ≠ 0 := by simp [Real.volume_Icc, hh']
  exact lt_of_le_of_lt ((convex_closedBall (B t) (ε/2)).set_average_mem
    Metric.isClosed_closedBall h0 measure_Icc_lt_top.ne ha hi) (half_lt_self hε)

/-- At almost every time on each compact interval, averaging also recovers the
physical current in its spatial L² norm, by Bochner-valued Lebesgue differentiation. -/
theorem timeMean_current_tendsto {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field}
    (sol : Solution G c B J) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), Tendsto (fun h => timeMean h J t) (𝓝[>] 0) (𝓝 (J t)) := by
  have hi : IntegrableOn J (Icc 0 T) := (sol.currentL2 T hT).integrable (by norm_num)
  have hI : IntervalIntegrable J volume 0 T := intervalIntegrable_iff.mpr
    (hi.mono_set (by rw [uIoc_of_le hT.le]; exact Ioc_subset_Icc_self))
  apply (ae_restrict_iff' measurableSet_Icc).2
  filter_upwards [hI.ae_hasDerivAt_integral] with t ht
  intro htI
  have hx : t ∈ uIcc 0 T := uIcc_of_le hT.le ▸ htI
  simpa [timeMean] using (ht hx t hx).tendsto_slope_zero_right

end Cowling.Weak
