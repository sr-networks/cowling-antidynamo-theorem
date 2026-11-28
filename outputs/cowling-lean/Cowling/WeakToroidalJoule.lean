module

public import Cowling.WeakToroidalDissipation

@[expose] public section

/-! The weak induction equation dissipates a nonnegative meridional Joule term.
Transport and the gradient of the weight remain in the energy estimate. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

def toroidalJoule {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε) (b j : Field) : ℝ :=
  inner ℝ j (weightProduct W (nonlinearToroidalCurrent he b j))

theorem toroidalJoule_continuous {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε) :
    Continuous (fun p : Field × Field => toroidalJoule W he p.1 p.2) :=
  continuous_snd.inner ((weightProduct_continuous W).comp (nonlinearToroidalCurrent_continuous he))

theorem toroidalJoule_density {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε) (b j : Field) :
    (fun x => inner ℝ (j x) ((weightProduct W (nonlinearToroidalCurrent he b j)) x)) =ᵐ[volume]
      fun x => W.value x*massCurvature ε (toroidalAmplitude x (b x))*‖j x-azimuthalPart x (j x)‖^2 := by
  filter_upwards [weightProduct_ae W (nonlinearToroidalCurrent he b j),nonlinearToroidalCurrent_ae he b j] with x h k
  rw [h,k,real_inner_smul_right,(toroidal_test_joule_density he x (b x) (j x)).1,mul_assoc]

/-- At every graph time the global pairing is the integral of the physical Joule density in the conductor. -/
theorem toroidalJoule_conductor {G : Set (E 3)} (hm : MeasurableSet G) (W : ToroidalTestWeight G)
    {ε : ℝ} (he : 0 < ε) {b j : Field} (hg : CurlGraph G b j) :
    toroidalJoule W he b j = ∫ x in G, W.value x*massCurvature ε (toroidalAmplitude x (b x))*‖j x-azimuthalPart x (j x)‖^2 := by
  rw [toroidalJoule,L2.inner_def,←integral_indicator hm]
  apply integral_congr_ae
  have hv := (ae_restrict_iff' hm.compl).mp hg.vacuum
  filter_upwards [hv,toroidalJoule_density W he b j] with x hx hd
  by_cases h : x ∈ G
  · simpa [h] using hd
  · simp only [indicator_of_notMem h]; rw [hx h,inner_zero_left]

theorem toroidalJoule_nonneg {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε)
    (hw : ∀ᵐ x ∂angularMeasure, 0 ≤ W.value x) (b j : Field) : 0 ≤ toroidalJoule W he b j := by
  rw [toroidalJoule,L2.inner_def]; apply integral_nonneg_of_ae
  filter_upwards [weightProduct_ae W (nonlinearToroidalCurrent he b j),nonlinearToroidalCurrent_ae he b j,
    angularMeasure_ae_iff.mp hw] with x h k hwx
  rw [h,k,real_inner_smul_right]; exact mul_nonneg hwx (toroidal_test_joule_density he x _ _).2

theorem toroidalJoule_integrable {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) {s t : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun r => toroidalJoule W he (B r) (J r)) (Ioc s t) := by
  rcases lt_or_ge 0 t with ht | ht
  · have hsub : Ioc s t ⊆ Ioc 0 t := Ioc_subset_Ioc_left hs
    have hB := (solution_field_memLp sol t).mono_measure (Measure.restrict_mono hsub (le_refl volume))
    have hJ := (sol.currentL2 t ht).mono_measure (Measure.restrict_mono (hsub.trans Ioc_subset_Icc_self) (le_refl volume))
    have hW := (abs_nonneg _).trans (W.value_bound 0)
    let p : ℝ → Field × Field := fun r => (B r,J r)
    have hp : AEStronglyMeasurable p (volume.restrict (Ioc s t)) := hB.aestronglyMeasurable.prodMk hJ.aestronglyMeasurable
    have hm := (toroidalJoule_continuous W he).comp_aestronglyMeasurable hp
    apply ((hJ.norm.integrable_mul hJ.norm).const_mul (W.bound*ε⁻¹)).mono' hm
    filter_upwards with r
    change |inner ℝ (J r) (weightProduct W (nonlinearToroidalCurrent he (B r) (J r)))| ≤ (W.bound*ε⁻¹)*(‖J r‖*‖J r‖)
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((weightProduct_norm_bound W _).trans
        (mul_le_mul_of_nonneg_left (nonlinearToroidal_norms he (B r) (J r)).2 hW)) (norm_nonneg _)).trans_eq (by ring))
  · simp [Ioc_eq_empty_of_le (ht.trans hs)]

/-- Resistivity dissipates at least its lower bound times the pairing with a
pointwise aligned test current. Transport is controlled by the conductor speed. -/
theorem emf_pair_joule_bound {G : Set (E 3)} (hm : MeasurableSet G) {η₀ V : ℝ} (hV : 0 ≤ V)
    (c : Coefficients) (B J : ℝ → Field) (t : ℝ) (k : Field) (e : Field)
    (he : e =ᵐ[volume] conductorEmfFun G c B J t)
    (hv : ∀ᵐ x ∂volume.restrict G, ‖c.velocity t x‖ ≤ V)
    (hη : ∀ᵐ x ∂volume.restrict G, η₀ ≤ c.eta (t,x))
    (hj : ∀ᵐ x ∂volume.restrict Gᶜ, J t x = 0)
    (hk : ∀ᵐ x ∂volume, 0 ≤ inner ℝ (J t x) (k x)) :
    inner ℝ k e+η₀*inner ℝ (J t) k ≤ (V*‖B t‖)*‖k‖ := by
  rw [L2.inner_def,L2.inner_def,←integral_const_mul,←integral_add (L2.integrable_inner k e) ((L2.integrable_inner (J t) k).const_mul η₀)]
  calc
    _ ≤ ∫ x, V*(‖B t x‖*‖k x‖) := by
      apply integral_mono_ae ((L2.integrable_inner k e).add ((L2.integrable_inner (J t) k).const_mul η₀))
        (((Lp.memLp (B t)).norm.integrable_mul (Lp.memLp k).norm).const_mul V)
      filter_upwards [he,(ae_restrict_iff' hm).mp hv,(ae_restrict_iff' hm).mp hη,(ae_restrict_iff' hm.compl).mp hj,hk] with x h hx hηx hjx hkx
      simp only [Pi.add_apply,Pi.mul_apply] at ⊢
      by_cases hG : x ∈ G
      · have hs₁ : inner ℝ (k x) (cross3 (c.velocity t x) (B t x)) = inner ℝ (cross3 (c.velocity t x) (B t x)) (k x) := real_inner_comm _ _
        have hs₂ : inner ℝ (k x) (J t x) = inner ℝ (J t x) (k x) := real_inner_comm _ _
        rw [h,conductorEmfFun,indicator_of_mem hG,inner_sub_right,real_inner_smul_right,hs₁,hs₂]
        have h₁ := (le_abs_self _).trans (abs_real_inner_le_norm (cross3 (c.velocity t x) (B t x)) (k x))
        have h₂ := mul_le_mul_of_nonneg_right ((norm_cross3_le (c.velocity t x) (B t x)).trans (mul_le_mul_of_nonneg_right (hx hG) (norm_nonneg (B t x)))) (norm_nonneg (k x))
        have h₃ := mul_le_mul_of_nonneg_right (hηx hG) hkx
        linarith only [h₁,h₂,h₃,mul_assoc V ‖B t x‖ ‖k x‖]
      · rw [h,conductorEmfFun,indicator_of_notMem hG,hjx hG,inner_zero_right,inner_zero_left,mul_zero,add_zero]; positivity
    _ ≤ _ := by
      rw [integral_const_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (field_norm_product_integral_le _ _) hV

/-- The signed resistive contribution survives the weak time chain rule. This
upper bound holds for the physical induction power at almost every time. -/
theorem solution_toroidal_power_bound {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    {ε : ℝ} (he : 0 < ε) (hw : ∀ᵐ x ∂angularMeasure, 0 ≤ W.value x)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ c : Coefficients, Admissible G c η₀ η₁ L →
      ∀ (B J : ℝ → Field), Solution G c B J →
      ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)),
        emfPair G c B J (weightedToroidalCurrent W he (B r) (J r)) r + η₀*toroidalJoule W he (B r) (J r) ≤
          (W.bound*ε⁻¹)*(V*‖B r‖*‖J r‖+(V*‖B r‖+η₁*‖J r‖)*‖B r‖) := by
  obtain ⟨V₁,h₁,hv⟩ := uniform_velocity_bound (η₀ := η₀) (η₁ := η₁) geo.isOpen.measurableSet geo.bounded hL
  obtain ⟨V₂,h₂,hd⟩ := solution_emf_dual_bound geo hη hη₁ hL
  let V := max V₁ V₂
  refine ⟨V,h₁.trans (le_max_left ..),?_⟩
  intro c hc B J sol
  filter_upwards [conductorEmf_ae geo hη hL hc B J,conductorEmf_pair geo hη hL hc B J,hv c hc,
    hc.2.2.2.2.2.2,sol.graph,(hd c hc B J sol).2] with r hr hp hvel hb hg hdual
  let k := weightProduct W (nonlinearToroidalCurrent he (B r) (J r))
  let f := weightCross W (nonlinearToroidalTest he (B r))
  have hW := (abs_nonneg _).trans (W.value_bound 0)
  have hk₀ : ∀ᵐ x ∂volume, 0 ≤ inner ℝ (J r x) (k x) := by
    filter_upwards [weightProduct_ae W (nonlinearToroidalCurrent he (B r) (J r)),nonlinearToroidalCurrent_ae he (B r) (J r),
      angularMeasure_ae_iff.mp hw] with x hx hy hwx
    change 0 ≤ inner ℝ (J r x) ((weightProduct W _) x)
    rw [hx,hy,real_inner_smul_right]; exact mul_nonneg hwx (toroidal_test_joule_density he x _ _).2
  have h₃ := emf_pair_joule_bound geo.isOpen.measurableSet (h₁.trans (le_max_left V₁ V₂)) c B J r k _ hr
    (hvel.mono (fun _ h => h.trans (le_max_left ..))) (hb.mono (fun _ h => h.1)) hg.vacuum hk₀
  have h₄ := (le_abs_self _).trans (hdual f)
  rw [←hp f] at h₄
  have hK : ‖k‖ ≤ (W.bound*ε⁻¹)*‖J r‖ :=
    ((weightProduct_norm_bound W _).trans (mul_le_mul_of_nonneg_left (nonlinearToroidal_norms he _ _).2 hW)).trans_eq (mul_assoc ..).symm
  have hF : ‖f‖ ≤ (W.bound*ε⁻¹)*‖B r‖ :=
    ((weightCross_norm_bound W _).trans (mul_le_mul_of_nonneg_left (nonlinearToroidal_norms he (B r) (J r)).1 hW)).trans_eq (mul_assoc ..).symm
  have hV : 0 ≤ V := h₁.trans (le_max_left ..)
  have hη' := hη.le.trans hη₁
  have h₅ := mul_le_mul_of_nonneg_left hK (mul_nonneg hV (norm_nonneg (B r)))
  have h₆ := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right (le_max_right V₁ V₂) (norm_nonneg (B r))) (le_refl (η₁*‖J r‖)))
    hF (norm_nonneg f) (add_nonneg (mul_nonneg hV (norm_nonneg _)) (mul_nonneg hη' (norm_nonneg _)))
  rw [←hp]; change inner ℝ (k+f) _+η₀*inner ℝ (J r) k ≤ _; rw [inner_add_left]
  change inner ℝ k _ + η₀*inner ℝ (J r) k ≤ V*‖B r‖*‖k‖ at h₃
  nlinarith only [h₃,h₄,h₅,h₆]

/-- The finite-energy estimate retains each cavity's change in mass and the integral
of the physical meridional Joule density. The speed bound is uniform over coefficients. -/
theorem solution_interval_joule_with_cavities {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    {ε : ℝ} (he : 0 < ε) (hw : ∀ᵐ x ∂angularMeasure, 0 ≤ W.value x) (R : Set (E 3) → ℝ)
    (hR : ∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ c : Coefficients, Admissible G c η₀ η₁ L →
      ∀ (B J : ℝ → Field), Solution G c B J → Axisymmetric (B 0) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      let bulk := fun r => ∫ x in G, W.value x*massDensity ε (physicalCirculation (B r) x) ∂angularMeasure
      bulk t-bulk s + ∑ D ∈ geo.finiteVacuum.toFinset, (toroidalNodeMass ε R (B t) D-toroidalNodeMass ε R (B s) D) +
        η₀*(∫ r in Ioc s t, ∫ x in G, W.value x*massCurvature ε (toroidalAmplitude x (B r x))*‖J r x-azimuthalPart x (J r x)‖^2)
        ≤ ∫ r in Ioc s t, (W.bound*ε⁻¹)*(V*‖B r‖*‖J r‖+(V*‖B r‖+η₁*‖J r‖)*‖B r‖) := by
  obtain ⟨V,hV,hp⟩ := solution_toroidal_power_bound geo W he hw hη hη₁ hL
  refine ⟨V,hV,?_⟩; intro c hc B J sol h₀ s t hs hst
  have ha : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), Axisymmetric (B r) := (ae_restrict_mem measurableSet_Ici).mono
    (fun _ ht => solution_preserves_initial_symmetry geo hη hη₁ hL hc sol h₀ ht)
  have hsub : Ioc s t ⊆ Ici 0 := fun _ h => hs.trans h.1.le
  have hgm := (Measure.restrict_mono hsub (le_refl volume))
  have hP := (solution_toroidal_mass_identity geo W he hw hη hη₁ hL hc sol ha hs hst).1
  have hj := toroidalJoule_integrable W he (t := t) sol hs
  have hJi : (∫ r in Ioc s t, toroidalJoule W he (B r) (J r)) =
      ∫ r in Ioc s t, ∫ x in G, W.value x*massCurvature ε (toroidalAmplitude x (B r x))*‖J r x-azimuthalPart x (J r x)‖^2 := by
    apply integral_congr_ae
    have hg : ∀ᵐ r ∂volume.restrict (Ioc s t), CurlGraph G (B r) (J r) := ae_mono hgm sol.graph
    exact hg.mono (fun _ h => toroidalJoule_conductor geo.isOpen.measurableSet W he h)
  rcases lt_or_ge 0 t with ht | ht
  · have hf : Ioc s t ⊆ Ioc 0 t := Ioc_subset_Ioc_left hs
    have hB := (solution_field_memLp sol t).mono_measure (Measure.restrict_mono hf (le_refl volume))
    have hJ := (sol.currentL2 t ht).mono_measure (Measure.restrict_mono (hf.trans Ioc_subset_Icc_self) (le_refl volume))
    have hr := ((((hB.norm.const_mul V).integrable_mul hJ.norm).add
      (((hB.norm.const_mul V).add (hJ.norm.const_mul η₁)).integrable_mul hB.norm)).const_mul (W.bound*ε⁻¹))
    have hi := integral_mono_ae (hP.add (hj.const_mul η₀)) hr (ae_mono hgm (hp c hc B J sol))
    simp only [Pi.add_apply,Pi.mul_apply] at hi
    rw [integral_add hP (hj.const_mul η₀),integral_const_mul,hJi] at hi
    dsimp only
    rw [solution_mass_balance_with_cavities geo W he hw R hR hη hη₁ hL hc sol h₀ hs hst]
    exact hi
  · obtain rfl : s = t := le_antisymm hst (ht.trans hs); simp

end Cowling.Weak
