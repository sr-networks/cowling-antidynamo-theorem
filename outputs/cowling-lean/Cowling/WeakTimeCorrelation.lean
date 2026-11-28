module

public import Cowling.WeakFaradaySource
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section

/-! Integrating the two endpoint tests over translated time windows identifies the
unaveraged mass derivative without requiring point values of the physical current at every time. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

abbrev TimeField := Lp Field 2 (volume : Measure ℝ)

def timeTranslate (v : TimeField) (h : ℝ) : TimeField :=
  Lp.compMeasurePreserving (fun x => x+h) (measurePreserving_add_right volume h) v

theorem timeTranslate_continuous (v : TimeField) : Continuous (timeTranslate v) := by
  let f : C(ℝ × ℝ,ℝ) := ⟨fun p => p.2+p.1,continuous_snd.add continuous_fst⟩
  exact (continuous_const (y := v)).compMeasurePreservingLp f.curry.continuous
    (fun y => measurePreserving_add_right volume y) (by norm_num)

/-- The correlation integrates the two translated time signals on the same fixed time window. -/
def timeCorrelation (I : Set ℝ) (k e : TimeField) (h : ℝ × ℝ) : ℝ :=
  ∫ r in I, inner ℝ (k (r+h.1)) (e (r+h.2))

theorem timeCorrelation_continuous (I : Set ℝ) (k e : TimeField) : Continuous (timeCorrelation I k e) := by
  have hμ : (volume : Measure ℝ).restrict I ≤ (1:ENNReal) • volume := by simpa using Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := I)
  let P : TimeField →L[ℝ] Lp Field 2 (volume.restrict I) := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ
  have h (f : TimeField) (d : ℝ) : P (timeTranslate f d) =ᵐ[volume.restrict I] fun r => f (r+d) :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ _).trans
      (ae_restrict_of_ae (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume d)))
  have heq : timeCorrelation I k e = fun p : ℝ × ℝ => inner ℝ (P (timeTranslate k p.1)) (P (timeTranslate e p.2)) := by
    funext p
    refine Eq.trans ?_ (L2.inner_def (P (timeTranslate k p.1)) (P (timeTranslate e p.2))).symm
    apply integral_congr_ae
    filter_upwards [h k p.1,h e p.2] with x hk he; rw [hk,he]
  rw [heq]
  exact ((P.continuous.comp (timeTranslate_continuous k)).comp continuous_fst).inner
    ((P.continuous.comp (timeTranslate_continuous e)).comp continuous_snd)

theorem time_shift_integral {g : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (a : ℝ) :
    (∫ u in Ioc a (a+h), g u) = ∫ y in Ioc 0 h, g (y+a) := by
  rw [←intervalIntegral.integral_of_le (by linarith : a ≤ a+h),←intervalIntegral.integral_of_le hh]
  simpa only [zero_add,add_comm h a] using (intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := h) g a).symm

/-- Fubini exchanges an endpoint test with the source integral over a forward time step. -/
theorem time_window_faraday_pair (s t d : ℝ) (k e : TimeField) {h : ℝ} (hh : 0 ≤ h) :
    IntegrableOn (fun r => ∫ u in Ioc r (r+h), inner ℝ (k (r+d)) (e u)) (Ioc s t) ∧
    (∫ r in Ioc s t, ∫ u in Ioc r (r+h), inner ℝ (k (r+d)) (e u)) =
      ∫ y in 0..h, timeCorrelation (Ioc s t) k e (d,y) := by
  let I := Ioc s t
  let D := Ioc (0:ℝ) h
  let F := fun p : ℝ × ℝ => inner ℝ (k (p.2+d)) (e (p.1+p.2))
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hm : Measurable F := (((Lp.stronglyMeasurable k).comp_measurable (measurable_snd.add_const d)).inner
    ((Lp.stronglyMeasurable e).comp_measurable (measurable_fst.add measurable_snd))).measurable
  have hme (v : TimeField) (a : ℝ) : MemLp (fun r => v (r+a)) 2 volume :=
    (Lp.memLp v).comp_measurePreserving (measurePreserving_add_right volume a)
  have hi (y : ℝ) : Integrable (fun r => F (y,r)) volume := by
    apply ((hme k d).norm.integrable_mul (hme e y).norm).mono'
    · exact (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · filter_upwards with r
      change |inner ℝ (k (r+d)) (e (y+r))| ≤ ‖k (r+d)‖*‖e (r+y)‖
      simpa only [add_comm y r] using abs_real_inner_le_norm (k (r+d)) (e (r+y))
  have hv (v : TimeField) (a : ℝ) : (∫ r, ‖v (r+a)‖^2) = ‖v‖^2 := by
    rw [integral_add_right_eq_self (fun r => ‖v r‖^2) a]
    simp_rw [←real_inner_self_eq_norm_sq]
    exact (L2.inner_def v v).symm
  have hμ : Integrable F ((volume.restrict D).prod (volume.restrict I)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun y => (hi y).integrableOn),?_⟩
    apply (integrable_const (μ := volume.restrict D) (‖k‖^2+‖e‖^2)).mono'
      (hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable)
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun r => norm_nonneg _))]
    calc
      _ ≤ ∫ r, ‖F (y,r)‖ := setIntegral_le_integral (hi y).norm (ae_of_all _ (fun _ => norm_nonneg _))
      _ ≤ ∫ r, ‖k (r+d)‖^2+‖e (r+y)‖^2 := by
        have hsq (v : TimeField) (a : ℝ) := (memLp_two_iff_integrable_sq_norm (hme v a).aestronglyMeasurable).mp (hme v a)
        apply integral_mono_ae (hi y).norm ((hsq k d).add (hsq e y))
        filter_upwards with r
        have hz := abs_real_inner_le_norm (k (r+d)) (e (y+r))
        change |inner ℝ (k (r+d)) (e (y+r))| ≤ ‖k (r+d)‖^2+‖e (r+y)‖^2
        rw [add_comm y r] at hz ⊢
        nlinarith only [hz,sq_nonneg (‖k (r+d)‖-‖e (r+y)‖),sq_nonneg ‖k (r+d)‖,sq_nonneg ‖e (r+y)‖]
      _ = _ := by rw [integral_add ((memLp_two_iff_integrable_sq_norm (hme k d).aestronglyMeasurable).mp (hme k d))
        ((memLp_two_iff_integrable_sq_norm (hme e y).aestronglyMeasurable).mp (hme e y)),hv,hv]
  have hfun (r) : (∫ u in Ioc r (r+h), inner ℝ (k (r+d)) (e u)) = ∫ y in D, F (y,r) := time_shift_integral hh r
  constructor
  · simp_rw [hfun]; exact hμ.integral_prod_right
  · simp_rw [hfun]; rw [intervalIntegral.integral_of_le hh]
    refine (integral_integral_swap (f := fun y r => F (y,r)) hμ).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with y
    apply integral_congr_ae
    filter_upwards with r
    simp only [F,add_comm y r]

/-- The average of a continuous two-parameter correlation on a shrinking time window
converges to its diagonal value. One endpoint may itself move with the step. -/
theorem shrinking_time_average {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun h => (∫ y in 0..h, f (h,y))/h) (𝓝[>] 0) (𝓝 (f (0,0))) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hf'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := (0,0))) (ε/2) (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro h hh hdist
  have hp : 0 < h := hh
  have hsmall : h < δ := by simpa [Real.dist_eq,abs_of_pos hp] using hdist
  have hi : IntervalIntegrable (fun y => f (h,y)) volume 0 h :=
    (hf.comp ((continuous_const (y := h)).prodMk continuous_id)).intervalIntegrable 0 h
  have hc := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := h) (C := ε/2)
    (f := fun y => f (h,y)-f (0,0)) (fun y hy => by
      have hy' := (uIoc_of_le hp.le ▸ hy)
      have hn : dist (h,y) (0,0) < δ := by
        change max (dist h 0) (dist y 0) < δ
        rw [max_lt_iff]; exact ⟨hdist,by simpa [Real.dist_eq,abs_of_pos hy'.1] using hy'.2.trans_lt hsmall⟩
      exact (hf' hn).le)
  rw [intervalIntegral.integral_sub hi (intervalIntegrable_const (c := f (0,0))),intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    Real.norm_eq_abs,abs_of_pos hp] at hc
  rw [Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_pos hp]
  apply lt_of_le_of_lt ((div_le_iff₀ hp).mpr hc) (half_lt_self hε)

/-- Endpoint flux bounds at almost every pair of translated times determine the exact
mass increment at arbitrary endpoints. Both time signals need only square integrability. -/
theorem mass_chain_from_endpoint_flux {m : ℝ → ℝ} (hm : Continuous m) (k e : TimeField)
    {s t : ℝ} (hst : s ≤ t)
    (hbound : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ᵐ r ∂volume.restrict (Ioc s t),
      (∫ u in Ioc r (r+h), inner ℝ (k r) (e u)) ≤ m (r+h)-m r ∧
      m (r+h)-m r ≤ ∫ u in Ioc r (r+h), inner ℝ (k (r+h)) (e u)) :
    m t-m s = ∫ r in Ioc s t, inner ℝ (k r) (e r) := by
  let C := timeCorrelation (Ioc s t) k e
  let f := fun a h => (∫ y in 0..h, m (a+y))/h
  have hM (a : ℝ) : Tendsto (f a) (𝓝[>] 0) (𝓝 (m a)) := by
    have hf : Continuous (fun p : ℝ × ℝ => m (a+p.2)) := hm.comp (continuous_const.add continuous_snd)
    simpa only [add_zero] using shrinking_time_average hf
  have hC := timeCorrelation_continuous (Ioc s t) k e
  have hlo : Tendsto (fun h => (∫ y in 0..h, C (0,y))/h) (𝓝[>] 0) (𝓝 (C (0,0))) :=
    shrinking_time_average (hC.comp (continuous_const.prodMk continuous_snd))
  have hhi : Tendsto (fun h => (∫ y in 0..h, C (h,y))/h) (𝓝[>] 0) (𝓝 (C (0,0))) := shrinking_time_average hC
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), (∫ y in 0..h, C (0,y))/h ≤ f t h-f s h ∧
      f t h-f s h ≤ (∫ y in 0..h, C (h,y))/h := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with h hp h₁
    have hp' : 0 < h := hp
    obtain ⟨hL,heL⟩ := time_window_faraday_pair s t 0 k e hp'.le
    obtain ⟨hU,heU⟩ := time_window_faraday_pair s t h k e hp'.le
    simp only [add_zero] at hL heL
    have hd : Continuous (fun r => m (r+h)-m r) := (hm.comp (continuous_id.add_const h)).sub hm
    have hi := (hd.integrableOn_Icc (μ := volume) (a := s) (b := t)).mono_set Ioc_subset_Icc_self
    have hlo' := integral_mono_ae hL hi ((hbound h hp' h₁.le).mono (fun _ z => z.1))
    have hhi' := integral_mono_ae hi hU ((hbound h hp' h₁.le).mono (fun _ z => z.2))
    rw [heL] at hlo'
    rw [heU] at hhi'
    have hdiff : (∫ r in Ioc s t, m (r+h)-m r) =
        (∫ y in 0..h, m (t+y))-(∫ y in 0..h, m (s+y)) := by
      rw [←intervalIntegral.integral_of_le hst,intervalIntegral.integral_sub
        (show IntervalIntegrable (fun r => m (r+h)) volume s t from (hm.comp (continuous_id.add_const h)).intervalIntegrable _ _) (hm.intervalIntegrable _ _),
        intervalIntegral.integral_comp_add_right m h,intervalIntegral.integral_comp_add_left m t,
        intervalIntegral.integral_comp_add_left m s,add_zero,add_zero]
      linarith only [intervalIntegral.integral_interval_sub_interval_comm (hm.intervalIntegrable (μ := volume) s t)
        (hm.intervalIntegrable (s+h) (t+h)) (hm.intervalIntegrable s (s+h))]
    rw [hdiff] at hlo' hhi'
    dsimp only [f]; rw [←sub_div]
    exact ⟨div_le_div_of_nonneg_right hlo' hp'.le,div_le_div_of_nonneg_right hhi' hp'.le⟩
  have heq : m t-m s = C (0,0) := le_antisymm
    (le_of_tendsto_of_tendsto ((hM t).sub (hM s)) hhi (hh.mono (fun _ h => h.2)))
    (le_of_tendsto_of_tendsto hlo ((hM t).sub (hM s)) (hh.mono (fun _ h => h.1)))
  simpa only [C,timeCorrelation,add_zero] using heq

end Cowling.Weak
