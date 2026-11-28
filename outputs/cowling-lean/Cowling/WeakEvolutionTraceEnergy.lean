module

public import Cowling.WeakEvolutionResolvent
public import Cowling.WeakUnaveragedTime

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling.Weak

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace V] in
theorem time_component_norm_sq {μ : Measure ℝ} (u : Lp V 2 μ) : (∫ r, ‖u r‖^2 ∂μ) = ‖u‖^2 := by
  simp_rw [←real_inner_self_eq_norm_sq]
  exact (L2.inner_def u u).symm

omit [CompleteSpace V] in
/-- Strong convergence of spatial contractions gives strong convergence of their action
on every square-integrable time trajectory. -/
theorem contraction_time_limit {μ : Measure ℝ} (S : ℕ → V →L[ℝ] V)
    (hn : ∀ n x, ‖S n x‖ ≤ ‖x‖) (hs : ∀ x, Tendsto (fun n => S n x) atTop (𝓝 x))
    (u : Lp V 2 μ) : Tendsto (fun n => (S n).compLpL 2 μ u) atTop (𝓝 u) := by
  let g := fun n (r : ℝ) => ‖S n (u r)-u r‖^2
  let b := fun r => 4*‖u r‖^2
  have h := (Lp.memLp u).aestronglyMeasurable
  have hg (n) : AEStronglyMeasurable (g n) μ := (((S n).continuous.comp_aestronglyMeasurable h).sub h).norm.pow 2
  have hb : Integrable b μ := ((memLp_two_iff_integrable_sq_norm h).mp (Lp.memLp u)).const_mul 4
  have hdom (n) : ∀ᵐ r ∂μ, ‖g n r‖ ≤ b r := by
    filter_upwards with r
    have h₂ := (norm_sub_le (S n (u r)) (u r)).trans (add_le_add (hn n _) (le_refl _))
    change |‖S n (u r)-u r‖^2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _)]
    have h₃ := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h₂
    dsimp only [b]; linarith only [h₃]
  have hlim := tendsto_integral_of_dominated_convergence b hg hb hdom (ae_of_all μ (fun r => by
    simpa only [g,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      using (((hs (u r)).sub_const (u r)).norm.pow 2)))
  have he (n) : (∫ r, g n r ∂μ) = ‖(S n).compLpL 2 μ u-u‖^2 := by
    rw [←time_component_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((S n).compLpL 2 μ u) u,(S n).coeFn_compLpL u] with r h₁ h₂
    simp only [h₁,Pi.sub_apply,h₂,g]
  have hzero : Tendsto (fun n => ‖(S n).compLpL 2 μ u-u‖^2) atTop (𝓝 0) := by simpa only [he,integral_zero] using hlim
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Function.comp_def,dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero]
    using (Real.continuous_sqrt.tendsto 0).comp hzero)

/-- The oscillation in magnetic energy of a spatially regularized trace is bounded by its
initial energy and the form-domain norms of the regularized source and trajectory. -/
theorem regularized_trace_energy (j : V →L[ℝ] H) {s T : ℝ} (hT : s ≤ T)
    (u f : Lp V 2 (volume.restrict (Ioc s T))) (p : ℝ → V) (hp : AbsolutelyContinuousOnInterval p s T)
    (hd : ∀ᵐ r ∂volume.restrict (Ioc s T), HasDerivAt p (f r) r)
    (hu : ∀ᵐ r ∂volume.restrict (Ioc s T), p r = j.adjoint (j (u r)))
    (Q : V →L[ℝ] V) (hQ : ∀ x, Q (j.adjoint (j x)) = j.adjoint (j (Q x))) {t : ℝ} (ht : t ∈ Icc s T) :
    let S := (j.adjoint.comp j).comp Q
    ‖j (Q (p t))‖^2 ≤ ‖j (Q (p s))‖^2 +
      ‖S.compLpL 2 (volume.restrict (Ioc s T)) f‖^2+‖S.compLpL 2 (volume.restrict (Ioc s T)) u‖^2 := by
  let μ := volume.restrict (Ioc s T)
  let S := (j.adjoint.comp j).comp Q
  let Y := fun r => j (Q (p r))
  let E := fun r => ‖Y r‖^2
  have hy : AbsolutelyContinuousOnInterval Y s T := (j.comp Q).lipschitzWith.comp_absolutelyContinuousOnInterval hp
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hy
  have hE : AbsolutelyContinuousOnInterval E s T := by
    apply (hn.mul hn).congr
    exact fun r _ => (pow_two ‖Y r‖).symm
  have hsub : uIcc s t ⊆ uIcc s T := by rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hEt := hE.mono hsub
  have hder : ∀ᵐ r ∂μ, deriv E r ≤ ‖S (f r)‖^2+‖S (u r)‖^2 := by
    filter_upwards [hd,hu] with r h hr
    have hY := ((j.comp Q).hasFDerivAt.comp_hasDerivAt r h).norm_sq
    change HasDerivAt E (2*inner ℝ (j (Q (p r))) (j (Q (f r)))) r at hY
    rw [hY.deriv,←ContinuousLinearMap.adjoint_inner_right,hr,hQ]
    change 2*inner ℝ (S (u r)) (S (f r)) ≤ _
    nlinarith only [real_inner_le_norm (S (u r)) (S (f r)),sq_nonneg (‖S (u r)‖-‖S (f r)‖)]
  have hi (v : Lp V 2 μ) : IntegrableOn (fun r => ‖S (v r)‖^2) (Ioc s T) :=
    (memLp_two_iff_integrable_sq_norm (S.comp_memLp (p := 2) (μ := μ) v).aestronglyMeasurable).mp (S.comp_memLp v)
  have heq (v : Lp V 2 μ) : (∫ r, ‖S (v r)‖^2 ∂μ) = ‖S.compLpL 2 μ v‖^2 := by
    rw [←time_component_norm_sq]
    exact integral_congr_ae ((S.coeFn_compLpL v).mono (fun _ h => congrArg (fun x => ‖x‖^2) h.symm))
  have hst : Ioc s t ⊆ Ioc s T := Ioc_subset_Ioc_right ht.2
  have hbound := (integral_mono_ae (hEt.intervalIntegrable_deriv.1) (((hi f).add (hi u)).mono_set hst)
    (ae_mono (Measure.restrict_mono hst (le_refl volume)) hder)).trans
    (setIntegral_mono_set ((hi f).add (hi u)) (ae_of_all _ (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (ae_of_all _ hst))
  have he := hEt.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht.1] at he
  rw [he] at hbound
  change E t - E s ≤ ∫ r, ‖S (f r)‖^2+‖S (u r)‖^2 ∂μ at hbound
  rw [integral_add (hi f) (hi u),heq,heq] at hbound
  change E t ≤ E s+_+_
  linarith only [hbound]

end Cowling.Weak
