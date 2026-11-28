module

public import Cowling.WeakTransportEvolution
public import Cowling.WeakComponentDamping
public import Cowling.WeakMeridionalFlowDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

/-- On every bounded time interval the diffusivity has finitely many spatial
profiles. Each profile can be multiplied by a measurable function of time. -/
def PiecewiseSeparableDiffusivity (G : Set (E 3)) (v : Coefficients) (a : ℝ) : Prop :=
  ∀ s T : ℝ, 0 ≤ s → s ≤ T → Relation.ReflTransGen
    (fun l r => l ≤ r ∧ ∃ w : PoloidalDiffusionScale, w.FactorsOn G v a l r) s T

theorem separable_diffusivity_of_profile {G : Set (E 3)} {v : Coefficients} {a : ℝ} (w : PoloidalDiffusionScale)
    (h : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∃ d ≥ a, ∀ᵐ x ∂volume.restrict G,
      v.eta (t,x)*(w.value (squareCoordinates x))^2 = d) : PiecewiseSeparableDiffusivity G v a :=
  fun _ _ hs hT => Relation.ReflTransGen.single ⟨hT,w,ae_mono (Measure.restrict_mono
    (show Ioc _ _ ⊆ Ici (0:ℝ) from fun _ hx => hs.trans hx.1.le) (le_refl volume)) h⟩

theorem separable_diffusivity_of_uniform {G : Set (E 3)} {v : Coefficients} {a : ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∃ d ≥ a, ∀ᵐ x ∂volume.restrict G, v.eta (t,x) = d) :
    PiecewiseSeparableDiffusivity G v a := by
  let w : PoloidalDiffusionScale := ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_lt_one,le_rfl⟩⟩
  apply separable_diffusivity_of_profile w
  simpa only [w,one_pow,mul_one] using h

/-- A physical pointwise comparison controls the norm in the conductor pivot.
Both potentials are recovered on the entire meridian. -/
theorem poloidal_restriction_norm_of_barrier {G : Set (E 3)} (geo : Geometry G) (u H : PoloidalJet) {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ᵐ y ∂volume.restrict meridianHalf, |poloidalValue u y| ≤ A*poloidalValue H y) :
    ‖poloidalRestriction geo u‖ ≤ A*‖poloidalRestriction geo H‖ := by
  let R := poloidalRestriction geo
  have he : ∀ᵐ p ∂conductorPivotMeasure G, ‖R u p‖ ≤ A*‖R H p‖ := by
    change ∀ᵐ p ∂(conductorDensity G).map squareCoordinates, ‖R u p‖ ≤ A*‖R H p‖
    rw [ae_map_iff squareCoordinates_continuous.measurable.aemeasurable
      (show MeasurableSet {p : ℝ × ℝ | ‖R u p‖ ≤ A*‖R H p‖} from measurableSet_le
        (Lp.stronglyMeasurable (R u)).measurable.norm (measurable_const.mul (Lp.stronglyMeasurable (R H)).measurable.norm)),conductorDensity_ae]
    have hval (v : PoloidalJet) := (poloidalRestriction_ae geo v).trans (ae_restrict_of_ae (poloidalCoefficient_ae v))
    filter_upwards [hval u,hval H,ae_restrict_of_ae (s := G) (radiusHeight_quasi.ae h),
      ae_restrict_of_ae (s := G) (radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet))] with x hu hh hx hr
    let y := radiusHeight x
    have hs := Real.sqrt_pos.mpr (show 0 < y.1 from hr)
    change |Real.sqrt y.1*u 2 y| ≤ A*(Real.sqrt y.1*H 2 y) at hx
    rw [abs_mul,abs_of_pos hs] at hx
    have h' : |u 2 y| ≤ A*|H 2 y| := by
      apply le_of_mul_le_mul_left (a := Real.sqrt y.1) _ hs
      exact hx.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hs.le) hA).trans_eq (by ring))
    change ‖R u (squareCoordinates x)‖ ≤ A*‖R H (squareCoordinates x)‖
    change R u (squareCoordinates x) = _ at hu
    change R H (squareCoordinates x) = _ at hh
    rw [hu,hh,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div]
    change |u 2 y|/|Real.sqrt y.1| ≤ A*(|H 2 y|/|Real.sqrt y.1|)
    exact (div_le_div_of_nonneg_right h' (abs_nonneg _)).trans_eq (by ring)
  have hn : ‖R u‖ ≤ ‖A • R H‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he,Lp.coeFn_smul A (R H)] with y hy hys
    simpa only [hys,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hA] using hy
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hA] using hn

/-- Every finite-energy weak solution with a piecewise separable diffusivity
obeys a uniform two-sided poloidal bound from a graph time in its first unit
interval. The full meridional and rotational velocity may vary measurably. -/
theorem solution_poloidal_transport_decay {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ k c rate K : ℝ, ∃ H : poloidalEnergySpace, 0 < k ∧ 0 < c ∧ 0 < rate ∧ 0 < K ∧
      RepresentsPoloidalJet (fun y => transmissionBarrier k c y.1 y.2) H.val ∧
      ∀ {v : Coefficients}, Admissible G v a M L → PiecewiseSeparableDiffusivity G v a →
      ∀ {B J}, Solution G v B J → Axisymmetric (B 0) →
      ∃ s ∈ Ioo (0:ℝ) 1, ∃ u : ℝ → poloidalEnergySpace,
        (∀ t ≥ 0, cylindricalCurl (u t) = meridionalProjection (B t)) ∧
        ∀ t ≥ s, let A := K*‖B 0‖*Real.exp (-rate*(t-s))
          (∀ᵐ y ∂volume.restrict meridianHalf, |poloidalValue (u t).val y| ≤ A*transmissionBarrier k c y.1 y.2) ∧
          ‖poloidalRestriction geo (u t).val‖ ≤ A*‖poloidalRestriction geo H.val‖ := by
  obtain ⟨k,c,rate,H,hk,hc,ht,hrep,hform,h⟩ := transport_order_on_profile geo ha hM hL
  obtain ⟨K,hK,hstart⟩ := solution_initial_poloidal_barrier geo ha hM hL hk hc
  refine ⟨k,c,rate,K,H,hk,hc,ht,hK,hrep,?_⟩
  intro v hv hsep B J sol hsym
  obtain ⟨u,huc,hcurl,hloc⟩ := h hv sol hsym
  have ho := poloidal_comparison_on_subintervals geo ha hM hL hv sol hsym huc hcurl H hrep hform
    (fun l r => ∃ w : PoloidalDiffusionScale, w.FactorsOn G v a l r) hsep
    (fun l r sign A hl hlr hA ⟨w,hw⟩ => hloc l r sign A hl hlr hA w hw)
  obtain ⟨s,hs,_,_,_,hi⟩ := hstart hv sol hsym (fun _ => True) (ae_of_all _ (fun _ => trivial))
  have hb := hi (hcurl s hs.1.le)
  have hA := mul_nonneg hK.le (norm_nonneg (B 0))
  have hu := ho s 1 _ hs.1.le hA (hb.mono (fun x hx => by simpa only [one_mul] using (le_abs_self _).trans hx))
  have hl := ho s (-1) _ hs.1.le hA (hb.mono (fun x hx => by simpa only [neg_one_mul] using (neg_le_abs _).trans hx))
  refine ⟨s,hs,u,hcurl,?_⟩
  intro t hst
  let A := K*‖B 0‖*Real.exp (-rate*(t-s))
  have hpoint : ∀ᵐ y ∂volume.restrict meridianHalf, |poloidalValue (u t).val y| ≤ A*transmissionBarrier k c y.1 y.2 := by
    filter_upwards [hu t hst,hl t hst] with y hp hn
    simp only [one_mul,neg_one_mul] at hp hn
    exact abs_le.mpr ⟨neg_le.mp hn,hp⟩
  refine ⟨hpoint,poloidal_restriction_norm_of_barrier geo _ _ (mul_nonneg hA (Real.exp_pos _).le) ?_⟩
  filter_upwards [hpoint,hrep 2,ae_restrict_mem isOpen_meridianHalf.measurableSet] with y hy hh hp
  change H.val 2 y = transmissionBarrier k c y.1 y.2/Real.sqrt y.1 at hh
  have ht' : poloidalValue H.val y = transmissionBarrier k c y.1 y.2 := by
    rw [poloidalValue,hh]; field_simp [(Real.sqrt_pos.mpr (show 0 < y.1 from hp)).ne']
  rwa [ht']

/-- The full physical meridional magnetic energy decays uniformly from time
zero for every allowed flow with piecewise separable diffusivity. The norm
counts the field in the conductor, every cavity and the exterior. -/
theorem weak_meridional_energy_decay {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) :
    ∃ K σ : ℝ, 0 < K ∧ 0 < σ ∧ ∀ {v : Coefficients}, Admissible G v a M L →
      PiecewiseSeparableDiffusivity G v a → ∀ {B J}, Solution G v B J → Axisymmetric (B 0) →
      ∀ t ≥ (0:ℝ), ‖meridionalProjection (B t)‖^2 ≤ K*Real.exp (-σ*t)*‖B 0‖^2 := by
  obtain ⟨_,_,rate,K,H,_,_,hr,hK,_,hpol⟩ := solution_poloidal_transport_decay geo ha hM hL
  obtain ⟨C,hC,hdamp⟩ := solution_component_damping geo ha hM hL
  obtain ⟨Q,_,hQ,_,hlocal⟩ := solution_initial_window geo ha hM hL
  let D := C*K^2*‖poloidalRestriction geo H.val‖^2
  let U := Real.exp (2*Q)+2*D
  let σ := min (1/2) (2*rate)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hσ : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ₁ : σ ≤ 1/2 := min_le_left ..
  have hU₀ : Real.exp (2*Q) ≤ U := by dsimp [U]; linarith only [hD]
  have hamp : D ≤ (1-σ)*U := by
    have hhalf : D ≤ (1/2)*U := by dsimp [U]; linarith only [(Real.exp_pos (2*Q)).le]
    exact hhalf.trans (mul_le_mul_of_nonneg_right (by linarith only [hσ₁]) hU.le)
  refine ⟨2*U*Real.exp σ,σ,by positivity,hσ,?_⟩
  intro v hv hsep B J sol hsym
  obtain ⟨s,hs,u,hcurl,hbound⟩ := hpol hv hsep sol hsym
  let E := fun r => ‖meridionalProjection (B r)‖^2/2
  have hstart r (hr : r ∈ Icc (0:ℝ) 1) : E r ≤ U*‖B 0‖^2 := by
    have hh := ((hlocal hv sol).1 r hr.1).trans (mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity : 0 ≤ 2*Q) hr.2)).trans hU₀) (sq_nonneg _))
    dsimp [E]
    linarith only [physical_component_energy_split (B r),sq_nonneg ‖azimuthalProjection (B r)‖,sq_nonneg ‖meridionalProjection (B r)‖,hh]
  intro t ht
  have hshift z (hz : z ≤ 1) : Real.exp (-σ*(t-z)) ≤ Real.exp σ*Real.exp (-σ*t) := by
    rw [←Real.exp_add]; apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_of_le_one_right hσ.le hz]
  have hend : ∃ z ≤ 1, E t ≤ U*‖B 0‖^2*Real.exp (-σ*(t-z)) := by
    rcases le_total t s with h|h
    · refine ⟨t,h.trans hs.2.le,?_⟩
      simpa using hstart t ⟨ht,h.trans hs.2.le⟩
    · refine ⟨s,hs.2.le,?_⟩
      have he := (solution_component_energy_derivatives geo ha hM hL hv sol hsym ht).1.1
      have hsub : uIcc s t ⊆ uIcc 0 t := by rw [uIcc_of_le h,uIcc_of_le ht]; exact Icc_subset_Icc_left hs.1.le
      apply ac_forced_energy_bound (κ := 1) (r := 2*rate) (A := D*‖B 0‖^2) h (he.mono hsub)
        (mul_nonneg hD (sq_nonneg _)) (min_le_right ..) (hstart s ⟨hs.1.le,hs.2.le⟩)
        ((mul_le_mul_of_nonneg_right hamp (sq_nonneg _)).trans_eq (mul_assoc ..))
      filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_left (b := t) hs.1.le) (le_refl volume))
        (hdamp hv sol hsym t ht),ae_restrict_mem measurableSet_Icc] with r hd hmem
      rw [one_mul]
      apply (hd.1 (u r) (hcurl r (hs.1.le.trans hmem.1))).trans
      have hh := (hbound r hmem.1).2
      have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hh)).mpr hh
      apply (mul_le_mul_of_nonneg_left hsq hC).trans_eq
      dsimp [D]; rw [mul_pow,mul_pow,mul_pow,←Real.exp_nat_mul]
      ring_nf
  obtain ⟨z,hz,he⟩ := hend
  have hh := he.trans (mul_le_mul_of_nonneg_left (hshift z hz) (mul_nonneg hU.le (sq_nonneg _)))
  dsimp [E] at hh
  linarith only [hh]

end Cowling.Weak
