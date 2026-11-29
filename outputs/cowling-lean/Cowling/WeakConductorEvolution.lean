module

public import Cowling.WeakPoloidalAmpere
public import Cowling.WeakPositiveTime
public import Cowling.WeakToroidalTime

@[expose] public section

/-! A solenoidal projection of a compact vertical field supplies an inverse-curl
Faraday test for a prescribed smooth toroidal source inside the conductor. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Cowling.Weak

/-- The intersection of the gradient annihilators is the physical solenoidal subspace. -/
def solenoidalSpace : Submodule ℝ Field :=
  ⨅ φ : Test ℝ, (innerSL ℝ (testField (gradTest φ))).ker

theorem mem_solenoidalSpace (b : Field) : b ∈ solenoidalSpace ↔ Solenoidal b := by
  rw [solenoidalSpace,Submodule.mem_iInf]
  apply forall_congr'; intro φ
  change inner ℝ (testField (gradTest φ)) b = 0 ↔ (∫ x, inner ℝ (b x) (gradTest φ x)) = 0
  rw [real_inner_comm,integral_against_test]

theorem isClosed_solenoidalSpace : IsClosed (solenoidalSpace : Set Field) := by
  rw [solenoidalSpace,Submodule.coe_iInf]
  exact isClosed_iInter (fun φ => (innerSL ℝ (testField (gradTest φ))).isClosed_ker)

theorem curl3_grad_test_zero (φ : Test ℝ) (x : E 3) : curl3 (gradTest φ) x = 0 := by
  have he (i j : Fin 3) : spatialPartial i (fun y => gradTest φ y j) x =
      spatialPartial j (fun y => gradTest φ y i) x := congrArg (fun q : Test ℝ => q x) (mixed_partialTest i j φ)
  ext i
  fin_cases i
  · exact sub_eq_zero.mpr (he 1 2)
  · exact sub_eq_zero.mpr (he 2 0)
  · exact sub_eq_zero.mpr (he 0 1)

/-- The curl of a compact smooth vector test is distributionally solenoidal. -/
theorem solenoidal_curl_test (v : Test (E 3)) : Solenoidal (testField (curlTest v)) := by
  intro φ
  change (∫ x, inner ℝ (testField (curlTest v) x) (gradTest φ x)) = 0
  calc
    _ = ∫ x, inner ℝ (curl3 v x) (gradTest φ x) := by
      apply integral_congr_ae
      filter_upwards [testField_eq_ae (curlTest v)] with x hx
      rw [hx,curlTest_apply]
    _ = ∫ x, inner ℝ (v x) (curl3 (gradTest φ) x) := (integral_test_curl _ _).symm
    _ = 0 := by
      apply integral_eq_zero_of_ae; filter_upwards with x
      simp [curl3_grad_test_zero]

/-- Every compact smooth vector field whose curl vanishes in the vacuum has a
solenoidal representative with the same curl and the same pairings with solenoidal fields. -/
theorem solenoidal_faraday_test {G : Set (E 3)} (v : Test (E 3))
    (hz : ∀ᵐ x ∂volume.restrict Gᶜ, curl3 v x = 0) :
    ∃ F : Field, CurlGraph G F (testField (curlTest v)) ∧
      ∀ b : Field, Solenoidal b → inner ℝ b F = inner ℝ b (testField v) := by
  let _ : CompleteSpace solenoidalSpace := isClosed_solenoidalSpace.completeSpace_coe
  let F := solenoidalSpace.starProjection (testField v)
  have hF : F ∈ solenoidalSpace := (solenoidalSpace.orthogonalProjectionOnto (testField v)).property
  have hp (b : Field) (hb : Solenoidal b) : inner ℝ F b = inner ℝ (testField v) b := by
    change inner ℝ (solenoidalSpace.starProjection _) b = _
    rw [solenoidalSpace.inner_starProjection_left_eq_right,solenoidalSpace.starProjection_eq_self_iff.mpr ((mem_solenoidalSpace b).2 hb)]
  refine ⟨F,?_,fun b hb => by simpa only [real_inner_comm b] using hp b hb⟩
  apply curlGraph_iff_hilbert_tests.mpr
  refine ⟨?_,?_,?_⟩
  · intro φ
    rw [←integral_against_test]; exact (mem_solenoidalSpace F).mp hF φ
  · intro w
    rw [hp _ (solenoidal_curl_test w)]
    simp only [←integral_against_test]
    calc
      _ = ∫ x, inner ℝ (v x) (curl3 w x) := by
        apply integral_congr_ae
        filter_upwards [testField_eq_ae v] with x hx
        rw [hx,curlTest_apply]
      _ = ∫ x, inner ℝ (curl3 v x) (w x) := integral_test_curl _ _
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [testField_eq_ae (curlTest v)] with x hx
        rw [hx,curlTest_apply]
  · filter_upwards [ae_restrict_of_ae (s := Gᶜ) (testField_eq_ae (curlTest v)),hz] with x hx hx'
    rw [hx,curlTest_apply,hx']

/-- A vertical primitive produces a Faraday graph test whose current is exactly
the prescribed smooth azimuthal probe. The pairing is the scalar potential moment. -/
theorem poloidal_inverse_curl_test {G : Set (E 3)} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hK : HasCompactSupport g) (hG : ∀ x ∉ G, meridianLift g x = 0) (hm : MeasurableSet G) :
    ∃ F : Field, CurlGraph G F (testField (azimuthalTest (physicalProfileTest hg hK))) ∧
      ∀ (b : Field) (w : ScalarField), Solenoidal b →
        (∀ φ : Test ℝ, (∫ x, w x*horizontalEuler φ x) = -(∫ x, b x 2*φ x)) →
        inner ℝ b F = ∫ x, w x*rhoSquared3 x*meridianLift g x := by
  obtain ⟨A,hA,hAr,hAK⟩ := compact_meridian_primitive hg hK
  have hr : ContDiff ℝ ∞ rhoSquared3 := by unfold rhoSquared3; fun_prop
  let φ : Test ℝ := ⟨meridianLift A,hA.comp (hr.prodMk (EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ).contDiff),hAK,subset_univ _⟩
  let V := vectorTest ![0,0,(-1/2:ℝ) • φ]
  let K := azimuthalTest (physicalProfileTest hg hK)
  have hp x := meridianLift_partial (hA.differentiable (by simp)) x
  have hcurl : curlTest V = K := by
    ext x i
    rw [curlTest_apply]
    have h0 : (fun y => V y 0) = 0 := rfl
    have h1 : (fun y => V y 1) = 0 := rfl
    have hs (i : Fin 3) : spatialPartial i (fun y => V y 2) x =
        (-1/2)*spatialPartial i (meridianLift A) x := partialTest_smul_value i _ φ x
    unfold curl3; simp only [h0,h1,hs,
      show ∀ i, spatialPartial i (0 : E 3 → ℝ) x = 0 by simp [spatialPartial],(hp x).1,(hp x).2.1,hAr]
    fin_cases i
    · change -1/2*(2*x 1*meridianLift g x)-0 = -(x 1*meridianLift g x); ring
    · change 0- -1/2*(2*x 0*meridianLift g x) = x 0*meridianLift g x; ring
    · change (0:ℝ)-0 = 0; ring
  have hzero : ∀ᵐ x ∂volume.restrict Gᶜ, curl3 V x = 0 := by
    filter_upwards [ae_restrict_mem hm.compl] with x hx
    rw [←curlTest_apply,hcurl]
    ext i; fin_cases i
    · change -(x 1*meridianLift g x) = 0; rw [hG x hx]; ring
    · change x 0*meridianLift g x = 0; rw [hG x hx]; ring
    · rfl
  obtain ⟨F,hF,hpair⟩ := solenoidal_faraday_test V hzero
  rw [hcurl] at hF
  refine ⟨F,hF,?_⟩
  intro b w hsol hax
  rw [hpair _ hsol,←integral_against_test]
  have hE (x) : horizontalEuler φ x = 2*rhoSquared3 x*meridianLift g x := by
    rw [horizontalEuler_apply]
    change x 0*spatialPartial 0 (meridianLift A) x+x 1*spatialPartial 1 (meridianLift A) x = _
    rw [(hp x).1,(hp x).2.1,hAr]; unfold rhoSquared3; ring
  have h₁ : (∫ x, w x*horizontalEuler φ x) = 2*(∫ x, w x*rhoSquared3 x*meridianLift g x) := by
    rw [←integral_const_mul]; apply integral_congr_ae; filter_upwards with x; rw [hE]; ring
  have h₂ : (∫ x, inner ℝ (b x) (V x)) = (-1/2)*(∫ x, b x 2*φ x) := by
    rw [←integral_const_mul]; apply integral_congr_ae; filter_upwards with x
    rw [inner_eq_dot,dot,Fin.sum_univ_three]
    change b x 0*0+b x 1*0+b x 2*((-1/2)*φ x) = _
    ring
  rw [h₂]
  linarith only [h₁,hax φ]

/-- The integrated conductor time equation for the poloidal potential follows
from the original Faraday law for every weak solution and every compact azimuthal
probe in the conductor. The inverse-curl test can extend into all vacuum components. -/
theorem solution_poloidal_conductor_evolution {G : Set (E 3)} (hm : MeasurableSet G)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) :
    ∃ w : ℝ → ScalarField, ContinuousOn w (Ici 0) ∧
      (∀ t φ, (∫ x, w t x*horizontalEuler φ x) = -(∫ x, B t x 2*φ x)) ∧
      ∀ (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hK : HasCompactSupport g),
        (∀ x ∉ G, meridianLift g x = 0) → ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        let K := testField (azimuthalTest (physicalProfileTest hg hK))
        IntegrableOn (emfPair G c B J K) (Ioc s t) ∧
        (∫ x, w t x*rhoSquared3 x*meridianLift g x)-(∫ x, w s x*rhoSquared3 x*meridianLift g x) =
          ∫ r in Ioc s t, emfPair G c B J K r := by
  obtain ⟨w,hc,hw⟩ := solution_axial_potential sol
  refine ⟨w,hc,fun t => (hw t).2,?_⟩
  intro g hg hK hG s t hs hst
  obtain ⟨F,hF,hp⟩ := poloidal_inverse_curl_test hg hK hG hm
  have h := sol.faraday _ _ hF s t hs hst
  rw [hp _ _ (solution_vacuumInitial hm sol (hs.trans hst)).1 (hw t).2,
    hp _ _ (solution_vacuumInitial hm sol hs).1 (hw s).2] at h
  exact h

theorem field_norm_product_integral_le (b k : Field) : (∫ x, ‖b x‖*‖k x‖) ≤ ‖b‖*‖k‖ := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (E 3))) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (f := fun x => ‖b x‖) (g := fun x => ‖k x‖)
    (ae_of_all _ (fun _ => norm_nonneg _)) (ae_of_all _ (fun _ => norm_nonneg _))
    (by simpa using (Lp.memLp b).norm) (by simpa using (Lp.memLp k).norm)
  simpa only [Real.rpow_two,←Real.sqrt_eq_rpow,field_energy_integral,Real.sqrt_sq (norm_nonneg _)] using h

/-- The conductor electromotive pairing is bounded uniformly over physical L²
test currents at almost every time, with a square-integrable time envelope. -/
theorem trajectory_emf_dual_bound {G : Set (E 3)} (geo : Geometry G)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ c : Coefficients, Admissible G c η₀ η₁ L →
      ∀ B J : ℝ → Field, ContinuousOn B (Ici 0) →
      (∀ T > (0:ℝ), MemLp J 2 (volume.restrict (Icc 0 T))) →
      let m := fun t => V*‖B t‖+η₁*‖J t‖
      (∀ T : ℝ, 0 < T → MemLp m 2 (volume.restrict (Icc 0 T))) ∧
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ K : Field, |emfPair G c B J K t| ≤ m t*‖K‖ := by
  obtain ⟨V,hV,hv⟩ := uniform_velocity_bound (η₀ := η₀) (η₁ := η₁) geo.isOpen.measurableSet geo.bounded hL
  refine ⟨V,hV,?_⟩
  intro c hc B J hcontB hJ
  constructor
  · intro T hT
    have hcont : ContinuousOn B (Icc (0:ℝ) T) := hcontB.mono (fun _ h => h.1)
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hB : MemLp B 2 (volume.restrict (Icc 0 T)) := MemLp.of_bound
      (hcont.aestronglyMeasurable measurableSet_Icc) C (ae_restrict_of_forall_mem measurableSet_Icc hC)
    exact (hB.norm.const_mul V).add ((hJ T hT).norm.const_mul η₁)
  · filter_upwards [hv c hc,hc.2.2.2.2.2.2] with t hv' hb
    intro K
    let f := fun x : E 3 => V*(‖B t x‖*‖K x‖)+η₁*(‖J t x‖*‖K x‖)
    have h₀ : 0 ≤ η₁ := hη.le.trans hη₁
    have hI (b : Field) : Integrable (fun x => ‖b x‖*‖K x‖) := (Lp.memLp b).norm.integrable_mul (Lp.memLp K).norm
    have hF : Integrable f := ((hI (B t)).const_mul V).add ((hI (J t)).const_mul η₁)
    calc
      |emfPair G c B J K t| ≤ ∫ x in G, f x := by
        rw [←Real.norm_eq_abs,emfPair]
        apply norm_integral_le_of_norm_le hF.integrableOn
        filter_upwards [hv',hb] with x hvel he
        have hj : ‖c.eta (t,x) • J t x‖ ≤ η₁*‖J t x‖ := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hη.le.trans he.1)]
          exact mul_le_mul_of_nonneg_right he.2.1 (norm_nonneg _)
        have hh := (norm_sub_le (cross3 (c.velocity t x) (B t x)) (c.eta (t,x) • J t x)).trans
          (add_le_add ((norm_cross3_le _ _).trans (mul_le_mul_of_nonneg_right hvel (norm_nonneg _))) hj)
        exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hh (norm_nonneg (K x))).trans_eq (by dsimp only [f]; ring))
      _ ≤ ∫ x, f x := setIntegral_le_integral hF (ae_of_all _ (fun x => by dsimp only [f]; positivity))
      _ = V*(∫ x, ‖B t x‖*‖K x‖)+η₁*(∫ x, ‖J t x‖*‖K x‖) := by
        dsimp only [f]
        rw [integral_add ((hI (B t)).const_mul V) ((hI (J t)).const_mul η₁),integral_const_mul,integral_const_mul]
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add ((mul_le_mul_of_nonneg_left (field_norm_product_integral_le _ _) hV).trans_eq (mul_assoc _ _ _).symm)
          ((mul_le_mul_of_nonneg_left (field_norm_product_integral_le _ _) h₀).trans_eq (mul_assoc _ _ _).symm)

/-- Every finite-energy Faraday solution has a square-integrable bound for the
conductor electromotive pairing on each finite time interval. -/
theorem solution_emf_dual_bound {G : Set (E 3)} (geo : Geometry G)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ c : Coefficients, Admissible G c η₀ η₁ L →
      ∀ B J : ℝ → Field, Solution G c B J →
      let m := fun t => V*‖B t‖+η₁*‖J t‖
      (∀ T : ℝ, 0 < T → MemLp m 2 (volume.restrict (Icc 0 T))) ∧
      ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ K : Field, |emfPair G c B J K t| ≤ m t*‖K‖ := by
  obtain ⟨V,hV,h⟩ := trajectory_emf_dual_bound geo hη hη₁ hL
  exact ⟨V,hV,fun c hc B J sol => h c hc B J sol.continuous sol.currentL2⟩

/-- Each smooth conductor moment of the recovered coefficient has the physical
Faraday source as its square-integrable time derivative on every finite interval. -/
theorem solution_poloidal_moment_time_derivative {G : Set (E 3)} (geo : Geometry G)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J : ℝ → Field} (sol : Solution G c B J) :
    ∃ w : ℝ → ScalarField, ContinuousOn w (Ici 0) ∧
      (∀ t φ, (∫ x, w t x*horizontalEuler φ x) = -(∫ x, B t x 2*φ x)) ∧
      ∀ (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hK : HasCompactSupport g),
        (∀ x ∉ G, meridianLift g x = 0) → ∀ T > (0:ℝ),
        let K := testField (azimuthalTest (physicalProfileTest hg hK))
        let f := emfPair G c B J K
        let v := fun r => ∫ x, w r x*rhoSquared3 x*meridianLift g x
        MemLp f 2 (volume.restrict (Ioc 0 T)) ∧ AbsolutelyContinuousOnInterval v 0 T ∧
          ∀ᵐ r ∂volume.restrict (Ioc 0 T), HasDerivAt v (f r) r := by
  obtain ⟨w,hc',hw,h⟩ := solution_poloidal_conductor_evolution geo.isOpen.measurableSet sol
  refine ⟨w,hc',hw,?_⟩
  intro g hg hK hG T hT
  let K := testField (azimuthalTest (physicalProfileTest hg hK))
  obtain ⟨V,_,hV⟩ := solution_emf_dual_bound geo hη hη₁ hL
  obtain ⟨hM,hb⟩ := hV c hc B J sol
  have hI := (h g hg hK hG _ _ le_rfl hT.le).1
  have hi := Measure.restrict_mono (Ioc_subset_Icc_self : Ioc (0:ℝ) T ⊆ Icc 0 T) (le_refl volume)
  have ha := Measure.restrict_mono (show Ioc (0:ℝ) T ⊆ Ici 0 from fun _ hx => hx.1.le) (le_refl volume)
  refine ⟨(((hM T hT).mono_measure hi).mul_const ‖K‖).mono' hI.aestronglyMeasurable ?_,?_⟩
  · filter_upwards [ae_mono ha hb] with r hr using hr K
  · exact faraday_observation_ac hT.le hI (fun r hr => (h g hg hK hG _ _ le_rfl hr.1).2)

end Cowling.Weak
