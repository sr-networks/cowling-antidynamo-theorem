module

public import Cowling.WeakConductorPivot
public import Cowling.WeakUnaveragedTime

@[expose] public section

/-! The weak Faraday equation determines the unaveraged conductor time derivative.
The positive part can therefore be paired directly with the physical electromotive field. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

def conductorEmfFun (G : Set (E 3)) (c : Coefficients) (B J : ℝ → Field) (r : ℝ) : E 3 → E 3 :=
  G.indicator (fun x => cross3 (c.velocity r x) (B r x) - c.eta (r,x) • J r x)

/-- The representative equals the physical electromotive field at every time where it is in L². -/
def conductorEmf (G : Set (E 3)) (c : Coefficients) (B J : ℝ → Field) (r : ℝ) : Field := by
  classical
  exact if h : MemLp (conductorEmfFun G c B J r) 2 volume then h.toLp _ else 0

theorem conductorEmf_ae {G : Set (E 3)} (geo : Geometry G) {η₀ η₁ L : ℝ} (hη : 0 < η₀)
    (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L) (B J : ℝ → Field) :
    ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), conductorEmf G c B J r =ᵐ[volume] conductorEmfFun G c B J r := by
  obtain ⟨V,_,hV⟩ := uniform_velocity_bound (η₀ := η₀) (η₁ := η₁) geo.isOpen.measurableSet geo.bounded hL
  filter_upwards [hV c hc,hc.2.2.2.2.2.2,hc.1.1.prodMk_left,hc.2.1.1.prodMk_left,
    hc.2.2.1.1.prodMk_left,hc.2.2.2.1.1.prodMk_left] with r hv hb hηm ham hzm hωm
  have hvm : AEStronglyMeasurable (c.velocity r) (volume.restrict G) := by
    have ha := ham.aemeasurable
    have hz := hzm.aemeasurable
    have hw := hωm.aemeasurable
    apply AEMeasurable.aestronglyMeasurable
    unfold Coefficients.velocity
    fun_prop
  have hi : MemLp (conductorEmfFun G c B J r) 2 volume :=
    (memLp_indicator_iff_restrict geo.isOpen.measurableSet.nullMeasurableSet).mpr
      (conductor_emf_memLp hvm hηm hv (hb.mono (fun _ h => (abs_of_pos (hη.trans_le h.1)).symm ▸ h.2.1)) _ _)
  simpa only [conductorEmf,dite_eq_left hi] using hi.coeFn_toLp

theorem conductorEmf_pair {G : Set (E 3)} (geo : Geometry G) {η₀ η₁ L : ℝ} (hη : 0 < η₀)
    (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L) (B J : ℝ → Field) :
    ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ K : Field,
      inner ℝ K (conductorEmf G c B J r) = emfPair G c B J K r := by
  filter_upwards [conductorEmf_ae geo hη hL hc B J] with r hi
  intro K
  rw [L2.inner_def,emfPair,←integral_indicator geo.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [hi] with x hx
  rw [hx]
  by_cases h : x ∈ G
  · simp only [conductorEmfFun,indicator_of_mem h]; exact real_inner_comm _ _
  · simp [conductorEmfFun,h]

def poloidalTimeSource {G : Set (E 3)} (geo : Geometry G) (c : Coefficients) (B J : ℝ → Field) (r : ℝ) : ConductorPivot G :=
  (conductorProbeLift geo.isOpen.measurableSet).toContinuousLinearMap.adjoint (conductorEmf G c B J r)

theorem poloidalTimeSource_pair {G : Set (E 3)} (geo : Geometry G) {η₀ η₁ L : ℝ} (hη : 0 < η₀)
    (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L) (B J : ℝ → Field) :
    ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ∀ q : ConductorPivot G,
      inner ℝ q (poloidalTimeSource geo c B J r) = emfPair G c B J (conductorProbeLift geo.isOpen.measurableSet q) r := by
  filter_upwards [conductorEmf_pair geo hη hL hc B J] with r hr
  intro q
  rw [poloidalTimeSource,ContinuousLinearMap.adjoint_inner_right]
  exact hr _

/-- The original conductor potential is locally absolutely continuous in the weighted L² pivot.
Its derivative is the projection of the actual conductor electromotive field for every weak solution. -/
theorem solution_poloidal_pivot_derivative {G : Set (E 3)} (geo : Geometry G)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J : ℝ → Field} (sol : Solution G c B J) :
    ∃ w : ℝ → ScalarField, ContinuousOn w (Ici 0) ∧
      (∀ t φ, (∫ x, w t x*horizontalEuler φ x) = -(∫ x, B t x 2*φ x)) ∧
      ∀ T > (0:ℝ), let u := fun r => conductorPotential geo (w r)
        let e := poloidalTimeSource geo c B J
        MemLp e 2 (volume.restrict (Ioc 0 T)) ∧ AbsolutelyContinuousOnInterval u 0 T ∧
          ∀ᵐ r ∂volume.restrict (Ioc 0 T), HasDerivAt u (e r) r := by
  obtain ⟨w,hw,hw',h⟩ := solution_poloidal_conductor_evolution geo.isOpen.measurableSet sol
  obtain ⟨V,hV₀,hV⟩ := solution_emf_dual_bound geo hη hη₁ hL
  obtain ⟨hM,hb⟩ := hV c hc B J sol
  have hpair := poloidalTimeSource_pair geo hη hL hc B J
  let e := poloidalTimeSource geo c B J
  have hnorm : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), ‖e r‖ ≤ V*‖B r‖+η₁*‖J r‖ := by
    filter_upwards [hb,hpair] with r hr hp
    have hk := hr (conductorProbeLift geo.isOpen.measurableSet (e r))
    rw [←hp,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),LinearIsometry.norm_map] at hk
    change ‖e r‖^2 ≤ _*‖e r‖ at hk
    by_cases hz : ‖e r‖ = 0
    · rw [hz]; exact add_nonneg (mul_nonneg hV₀ (norm_nonneg _)) (mul_nonneg (hη.le.trans hη₁) (norm_nonneg _))
    · exact (le_of_mul_le_mul_right (by simpa only [pow_two] using hk) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)))
  refine ⟨w,hw,hw',?_⟩
  intro T hT
  have hμ (z : ℝ) := Measure.restrict_mono (show Ioc (0:ℝ) z ⊆ Ici 0 from fun _ hx => hx.1.le) (le_refl volume)
  have hm := (hM T hT).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))
  let u := fun r => conductorPotential geo (w r)
  have : IsFiniteMeasure (conductorPivotMeasure G) := conductorPivot_finite geo.bounded geo.isOpen.measurableSet
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨he,_,ha,hd⟩ := dense_observations_time_derivative hT.le u e (conductor_smooth_probes_dense geo)
    hm (ae_mono (hμ T) hnorm) (by
      rintro q ⟨g,hg,hk,hs,hq⟩
      let K := testField (azimuthalTest (physicalProfileTest hg hk))
      have hK := conductorProbeLift_smooth geo q hg hk hs hq
      have htest (z : ℝ) : (fun r => inner ℝ q (e r)) =ᵐ[volume.restrict (Ioc 0 z)] emfPair G c B J K := by
        filter_upwards [ae_mono (hμ z) hpair] with r hr
        exact (hr q).trans (by rw [hK])
      have hobs := h g hg hk (meridianProbe_vanishes_off geo hs)
      refine ⟨(hobs 0 T le_rfl hT.le).1.congr (htest T).symm,?_⟩
      intro z hz
      rw [inner_sub_right,conductorPotential_smooth_pair geo _ q hs hq,conductorPotential_smooth_pair geo _ q hs hq]
      exact (hobs 0 z le_rfl hz.1).2.trans (integral_congr_ae (htest z).symm))
  exact ⟨he,ha,hd⟩

/-- The unaveraged moving positive part pairs directly with Faraday's physical source,
including the exact correction from a time-dependent barrier. -/
theorem solution_unaveraged_positive_test {G : Set (E 3)} (geo : Geometry G)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J : ℝ → Field} (sol : Solution G c B J) :
    ∃ w : ℝ → ScalarField, (∀ t φ, (∫ x, w t x*horizontalEuler φ x) = -(∫ x, B t x 2*φ x)) ∧
      ∀ T > (0:ℝ), ∀ (H : ConductorPivot G) (a : ℝ → ℝ), ContDiff ℝ 1 a →
        let z := fun r => conductorPotential geo (w r)-a r • H
        let p := fun r => Lp.posPart (z r)
        AbsolutelyContinuousOnInterval (fun r => positiveEnergy (z r)) 0 T ∧
        positiveEnergy (z T)-positiveEnergy (z 0) = ∫ r in Ioc 0 T,
          emfPair G c B J (conductorProbeLift geo.isOpen.measurableSet (p r)) r - deriv a r*inner ℝ (p r) H := by
  obtain ⟨w,_,hw,h⟩ := solution_poloidal_pivot_derivative geo hη hη₁ hL hc sol
  refine ⟨w,hw,?_⟩
  intro T hT H a ha
  obtain ⟨_,hc',hd⟩ := h T hT
  obtain ⟨hE,hp⟩ := unaveraged_positive_energy hT.le hc' hd H ha
  refine ⟨hE,hp.trans (integral_congr_ae ?_)⟩
  filter_upwards [ae_mono (Measure.restrict_mono (show Ioc (0:ℝ) T ⊆ Ici 0 from fun _ hx => hx.1.le) (le_refl volume))
    (poloidalTimeSource_pair geo hη hL hc B J)] with r hr
  rw [inner_sub_right,real_inner_smul_right,hr]

end Cowling.Weak
