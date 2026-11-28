module

public import Cowling.WeakAllCavityFlux
public import Cowling.WeakSolutionSymmetry

@[expose] public section

/-! The original weak trajectory obeys the nonlinear mass balance in time. The
resistive part contains a nonnegative quadratic dissipation in the meridional current. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

theorem field_norm_domination {f g : Field} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂volume, ‖f x‖ ≤ C*‖g x‖) : ‖f‖ ≤ C*‖g‖ := by
  calc
    _ ≤ ‖C • g‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [h,Lp.coeFn_smul C g] with x hx hs
      simpa only [hs,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hC] using hx
    _ = _ := by rw [norm_smul,Real.norm_of_nonneg hC]

theorem nonlinearToroidal_norms {ε : ℝ} (he : 0 < ε) (b j : Field) :
    ‖nonlinearToroidalTest he b‖ ≤ ε⁻¹*‖b‖ ∧ ‖nonlinearToroidalCurrent he b j‖ ≤ ε⁻¹*‖j‖ := by
  constructor
  · apply field_norm_domination (inv_nonneg.mpr he.le)
    filter_upwards [nonlinearToroidalTest_ae he b] with x hx
    rw [hx,toroidalTestValue,norm_smul,Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_right (massSlope_bounds he (toroidalAmplitude x (b x))).2 (norm_nonneg (unitCavityField x))
    have hθ := azimuthalPart_norm_le x (b x)
    rw [azimuthalPart,norm_smul,Real.norm_eq_abs] at hθ
    exact h.trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hθ (inv_nonneg.mpr he.le)))
  · apply field_norm_domination (inv_nonneg.mpr he.le)
    filter_upwards [nonlinearToroidalCurrent_ae he b j] with x hx
    rw [hx,toroidalTestCurrent,norm_smul,Real.norm_eq_abs]
    apply mul_le_mul ((mass_multipliers he).2.2 _) _ (norm_nonneg _) (inv_nonneg.mpr he.le)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [azimuthalPart_energy x (j x),sq_nonneg ‖azimuthalPart x (j x)‖]

theorem weightProduct_norm_bound {G : Set (E 3)} (W : ToroidalTestWeight G) (k : Field) :
    ‖weightProduct W k‖ ≤ W.bound*‖k‖ := by
  apply field_norm_domination ((abs_nonneg _).trans (W.value_bound 0))
  filter_upwards [weightProduct_ae W k] with x hx
  rw [hx,norm_smul]; exact mul_le_mul_of_nonneg_right (W.value_bound x) (norm_nonneg _)

theorem weightCross_norm_bound {G : Set (E 3)} (W : ToroidalTestWeight G) (f : Field) :
    ‖weightCross W f‖ ≤ W.bound*‖f‖ := by
  apply field_norm_domination ((norm_nonneg _).trans (W.grad_bound 0))
  filter_upwards [weightCross_ae W f] with x hx
  rw [hx]; exact (norm_cross3_le _ _).trans (mul_le_mul_of_nonneg_right (W.grad_bound x) (norm_nonneg _))

theorem weightedToroidalCurrent_bound {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε) (b j : Field) :
    ‖weightedToroidalCurrent W he b j‖ ≤ (W.bound*ε⁻¹)*(‖b‖+‖j‖) := by
  have hW := (norm_nonneg _).trans (W.grad_bound 0)
  obtain ⟨hf,hk⟩ := nonlinearToroidal_norms he b j
  exact (norm_add_le _ _).trans ((add_le_add ((weightProduct_norm_bound W _).trans (mul_le_mul_of_nonneg_left hk hW))
    ((weightCross_norm_bound W _).trans (mul_le_mul_of_nonneg_left hf hW))).trans_eq (by ring))

theorem weightedToroidalCurrent_continuous {G : Set (E 3)} (W : ToroidalTestWeight G) {ε : ℝ} (he : 0 < ε) :
    Continuous (fun p : Field × Field => weightedToroidalCurrent W he p.1 p.2) :=
  ((weightProduct_continuous W).comp (nonlinearToroidalCurrent_continuous he)).add
    ((weightCross_continuous W).comp ((nonlinearToroidalTest_continuous he).comp continuous_fst))

theorem solution_field_memLp {G : Set (E 3)} {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J)
    (T : ℝ) : MemLp B 2 (volume.restrict (Ioc 0 T)) := by
  have h : ContinuousOn B (Icc (0:ℝ) T) := sol.continuous.mono (fun _ h => h.1)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact (MemLp.of_bound (p := 2) (h.aestronglyMeasurable measurableSet_Icc) C
    (ae_restrict_of_forall_mem measurableSet_Icc hC)).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))

/-- The weighted mass, including the vacuum mass, obeys an unaveraged identity between
every two nonnegative times on an axisymmetric solution. Admissibility is derived from its graph. -/
theorem solution_toroidal_mass_identity {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    {ε : ℝ} (he : 0 < ε) (hW : ∀ᵐ x ∂angularMeasure, 0 ≤ W.value x)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J : ℝ → Field} (sol : Solution G c B J) (ha : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), Axisymmetric (B r))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let m := fun r => weightedMass angularMeasure ε W.value (physicalCirculation (B r))
    let P := fun r => emfPair G c B J (weightedToroidalCurrent W he (B r) (J r)) r
    IntegrableOn P (Ioc s t) ∧ m t-m s = ∫ r in Ioc s t, P r := by
  let M := fun b : Field => weightedMass angularMeasure ε W.value (physicalCirculation b)
  have hb := hW.mono (fun x hx => And.intro hx ((le_abs_self _).trans (W.value_bound x)))
  have hW₀ := (norm_nonneg _).trans (W.grad_bound 0)
  have hM : Continuous M := continuous_iff_continuousAt.mpr (fun b => by
    obtain ⟨_,_,hd⟩ := physical_toroidal_mass_derivative he hW₀ W.value_measurable.aestronglyMeasurable hb b
    exact hd.continuousAt)
  apply solution_convex_faraday_chain geo hη hη₁ hL hc sol (fun r => M (B r)) (fun r => weightedToroidalTest W he (B r))
    (fun r => weightedToroidalCurrent W he (B r) (J r)) (hM.comp_continuousOn sol.continuous) _ _ _ hs hst
  · intro T hT
    have hB := solution_field_memLp sol T
    have hJ := (sol.currentL2 T hT).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))
    apply ((hB.norm.add hJ.norm).const_mul (W.bound*ε⁻¹)).mono'
      ((weightedToroidalCurrent_continuous W he).comp_aestronglyMeasurable (hB.aestronglyMeasurable.prodMk hJ.aestronglyMeasurable))
    exact ae_of_all _ (fun r => weightedToroidalCurrent_bound W he (B r) (J r))
  · filter_upwards [sol.graph,ha] with r hg hr using weighted_nonlinear_toroidal_graph W he hg hr
  · intro r z _ _
    obtain ⟨F,hF,hp⟩ := physical_mass_endpoint_tests he W.value_measurable.aestronglyMeasurable hb
    have h (b) : F b = weightedToroidalTest W he b := Lp.ext ((hF b).trans (weightedToroidalTest_ae W he b).symm)
    simpa only [h] using hp (B r) (B z)

/-- The pairing with the physical current extracts exactly the nonnegative meridional
Joule density, including at points with zero toroidal circulation. -/
theorem toroidal_test_joule_density {ε : ℝ} (he : 0 < ε) (x b j : E 3) :
    inner ℝ j (toroidalTestCurrent ε x b j) = massCurvature ε (toroidalAmplitude x b)*‖j-azimuthalPart x j‖^2 ∧
    0 ≤ inner ℝ j (toroidalTestCurrent ε x b j) := by
  let p := j-azimuthalPart x j
  have hp : inner ℝ j p = ‖p‖^2 := by
    calc
      _ = inner ℝ p p + inner ℝ (azimuthalPart x j) p := by rw [←inner_add_left,sub_add_cancel]
      _ = _ := by
        rw [real_inner_self_eq_norm_sq,real_inner_comm p (azimuthalPart x j),azimuthalPart_orthogonal,add_zero]
  change inner ℝ j (massCurvature ε (toroidalAmplitude x b) • p) = _ ∧ 0 ≤ inner ℝ j (massCurvature ε (toroidalAmplitude x b) • p)
  rw [real_inner_smul_right,hp]
  have hc : 0 ≤ massCurvature ε (toroidalAmplitude x b) := by unfold massCurvature; positivity
  exact ⟨rfl,mul_nonneg hc (sq_nonneg _)⟩

/-- The cavity mass is zero on absorbing components. On each off-axis cavity the
coefficient multiplies the regularized mass of its own normalized magnetic moment. -/
def toroidalNodeMass (ε : ℝ) (R : Set (E 3) → ℝ) (b : Field) (D : Set (E 3)) : ℝ := by
  classical
  exact if isToroidalCavity D then R D*massDensity ε (normalizedCavityMoment D b)*cavityCapacity D else 0

theorem solution_mass_all_components {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    {ε : ℝ} (he : 0 < ε) (hw : ∀ᵐ x ∂angularMeasure, 0 ≤ W.value x) (R : Set (E 3) → ℝ)
    (hR : ∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D)
    {c : Coefficients} {B J : ℝ → Field} (sol : Solution G c B J) {t : ℝ} (ht : 0 ≤ t) (ha : Axisymmetric (B t)) :
    weightedMass angularMeasure ε W.value (physicalCirculation (B t)) =
      (∫ x in G, W.value x*massDensity ε (physicalCirculation (B t) x) ∂angularMeasure)+
      ∑ D ∈ geo.finiteVacuum.toFinset, toroidalNodeMass ε R (B t) D := by
  classical
  have hfr : ∀ᵐ x ∂volume, x ∉ frontier G := by simpa [ae_iff] using smoothBoundary_volume_zero geo.isOpen geo.physicalBoundary
  have hb := hw.mono (fun x hx => And.intro hx ((le_abs_self _).trans (W.value_bound x)))
  rw [weightedMass,integral_all_components_of_null_boundary geo (angularMeasure_absolutelyContinuous.ae_le hfr)
    (weightedMass_integrable he W.value_measurable.aestronglyMeasurable hb (physicalCirculation (B t)))]
  congr 1; apply Finset.sum_congr rfl
  intro D hD'
  have hD := geo.finiteVacuum.mem_toFinset.mp hD'
  by_cases h : isToroidalCavity D
  · rw [toroidalNodeMass,ite_eq_left h]
    exact (solution_cavity_mode_storage geo hD h.1 h.2 sol ht ha (hR D hD h)).2
  · rw [toroidalNodeMass,ite_eq_right h]
    obtain ⟨A,hA,_,hz⟩ := solution_vacuum_circulation geo.isOpen.measurableSet hD sol ht ha
    have haxis : ∃ x ∈ D, rhoSquared3 x = 0 := by
      by_cases hbd : Bornology.IsBounded D
      · by_contra! hn; exact h ⟨hbd,hn⟩
      · exact unbounded_vacuum_meets_axis geo.bounded hD hbd
    rw [hz haxis] at hA
    have hD₀ := (vacuumComponent_open_disjoint hD).1.measurableSet
    have hzero := (ae_restrict_iff' hD₀).mp hA
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hD₀,ae_restrict_of_ae (s := D) (circulationField_ae (B t)),
      ae_restrict_of_ae (s := D) (angularMeasure_absolutelyContinuous.ae_le hzero)] with x hx hA' h₀
    change physicalCirculation (B t) x = _ at hA'
    change W.value x*massDensity ε (physicalCirculation (B t) x) = 0
    simp [hA',h₀ hx,massDensity,Real.sqrt_sq he.le]

/-- This is the exact weak time balance for the conductor plus all regularized cavity masses.
The exterior and the axis-touching components contribute zero. -/
theorem solution_mass_balance_with_cavities {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    {ε : ℝ} (he : 0 < ε) (hw : ∀ᵐ x ∂angularMeasure, 0 ≤ W.value x) (R : Set (E 3) → ℝ)
    (hR : ∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J : ℝ → Field} (sol : Solution G c B J) (h₀ : Axisymmetric (B 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let bulk := fun r => ∫ x in G, W.value x*massDensity ε (physicalCirculation (B r) x) ∂angularMeasure
    bulk t-bulk s+∑ D ∈ geo.finiteVacuum.toFinset, (toroidalNodeMass ε R (B t) D-toroidalNodeMass ε R (B s) D) =
      ∫ r in Ioc s t, emfPair G c B J (weightedToroidalCurrent W he (B r) (J r)) r := by
  have ha : ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), Axisymmetric (B r) := (ae_restrict_mem measurableSet_Ici).mono
    (fun _ ht => solution_preserves_initial_symmetry geo hη hη₁ hL hc sol h₀ ht)
  have h := (solution_toroidal_mass_identity geo W he hw hη hη₁ hL hc sol ha hs hst).2
  dsimp only at h
  rw [solution_mass_all_components geo W he hw R hR sol hs (solution_axisymmetric_at sol ha hs),
    solution_mass_all_components geo W he hw R hR sol (hs.trans hst) (solution_axisymmetric_at sol ha (hs.trans hst))] at h
  dsimp only; rw [Finset.sum_sub_distrib]; linarith only [h]

/-- At a space point the induction power equals its two transport and weight-gradient
terms minus the resistive meridional Joule term. -/
theorem toroidal_power_split {ε : ℝ} (he : 0 < ε) (w η : ℝ) (D v x b j : E 3) :
    let T := toroidalTestValue ε x b
    let K := toroidalTestCurrent ε x b j
    inner ℝ (cross3 v b-η • j) (w • K+cross3 D T) =
      w*inner ℝ (cross3 v b) K+inner ℝ (cross3 v b-η • j) (cross3 D T)-
      η*w*massCurvature ε (toroidalAmplitude x b)*‖j-azimuthalPart x j‖^2 := by
  simp only [inner_add_right,real_inner_smul_right,inner_sub_left,real_inner_smul_left,(toroidal_test_joule_density he x b j).1]
  ring

/-- Symmetry of the initial field suffices for nonlinear space-time testing on
every finite-energy solution. The test has its computed physical curl and its
matching value on every vacuum component on one full-measure set of times. -/
theorem solution_nonlinear_test_admissible {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    {ε : ℝ} (he : 0 < ε) (R : Set (E 3) → ℝ)
    (hR : ∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D)
    {η₀ η₁ L : ℝ} (hη : 0 < η₀) (hη₁ : η₀ ≤ η₁) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c η₀ η₁ L)
    {B J : ℝ → Field} (sol : Solution G c B J) (h₀ : Axisymmetric (B 0)) :
    ∀ᵐ r ∂volume.restrict (Ici (0:ℝ)), CurlGraph G (weightedToroidalTest W he (B r)) (weightedToroidalCurrent W he (B r) (J r)) ∧
      ∀ D ∈ vacuumComponents G, CarriesMode D (weightedToroidalTest W he (B r)) (cavityTestCoefficient ε R (B r) D) := by
  filter_upwards [sol.graph,ae_restrict_mem measurableSet_Ici] with r hg hr
  have ha := solution_preserves_initial_symmetry geo hη hη₁ hL hc sol h₀ hr
  exact ⟨weighted_nonlinear_toroidal_graph W he hg ha,fun _ hD => solution_all_vacuum_test_values geo W he R hR sol hr ha hD⟩

end Cowling.Weak
