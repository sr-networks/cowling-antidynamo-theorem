module
public import Cowling.WeakEnergyAmpere
public import Cowling.WeakPoloidalTimeEquation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

/-- The scalar coefficient of every cylindrical energy jet gives its global
distributional curl on all Cartesian probes, including probes crossing the axis. -/
theorem poloidal_coefficient_curl (v : poloidalEnergySpace) (τ : Test (E 3)) :
    inner ℝ (cylindricalCurl v) (testField τ) =
      inner ℝ (poloidalCoefficient v.val) (scalarTestField (angularTestMoment (curlTest τ))) := by
  let S := {w : PoloidalJet | inner ℝ (meridianFieldLift (meridionalCurlMap w)) (testField τ) =
      inner ℝ (poloidalCoefficient w) (scalarTestField (angularTestMoment (curlTest τ)))}
  have hc : IsClosed S := isClosed_eq ((meridianFieldLift.continuous.comp meridionalCurlMap.continuous).inner continuous_const)
    (poloidalCoefficient.continuous.inner continuous_const)
  change v.val ∈ S
  apply closure_minimal _ hc v.property
  intro w hw
  let q : poloidalEnergySpace := ⟨w,poloidalTestCore.le_topologicalClosure hw⟩
  obtain ⟨P,hP,hK,hcurl,hcoef⟩ := poloidal_core_physical (v := q) hw
  change inner ℝ (cylindricalCurl q) (testField τ) = _
  rw [←integral_against_test,L2.inner_def]
  have h1 : (∫ x, inner ℝ (cylindricalCurl q x) (τ x)) = ∫ x, inner ℝ (τ x) (curl3 P x) :=
    integral_congr_ae (hcurl.mono (fun x hx => by dsimp only; rw [hx,real_inner_comm]))
  rw [h1,curl_pair_C1 (τ.contDiff.of_le (by simp)) hP hK]
  apply integral_congr_ae
  filter_upwards [hcoef,scalarTestField_ae (angularTestMoment (curlTest τ))] with x hx hy
  rw [hx,hy,real_inner_smul_right]
  change _ = ((x 0*(curlTest τ x) 1-x 1*(curlTest τ x) 0)*poloidalCoefficient w x)
  rw [curlTest_apply,inner_eq_dot,dot,Fin.sum_univ_three]
  simp [rotationGenerator]; ring

theorem poloidal_coefficient_axial {b : Field} {u : poloidalEnergySpace}
    (hb : cylindricalCurl u = meridionalProjection b) (φ : Test ℝ) :
    (∫ x, poloidalCoefficient u.val x*horizontalEuler φ x) = -(∫ x, b x 2*φ x) := by
  let τ := vectorTest ![0,0,φ]
  have h := poloidal_coefficient_curl u τ
  rw [hb,←integral_against_test,L2.inner_def] at h
  have lhs : (∫ x, inner ℝ (meridionalProjection b x) (τ x)) = ∫ x, b x 2*φ x := by
    apply integral_congr_ae
    filter_upwards [meridionalProjection_ae b] with x hx
    rw [hx,inner_eq_dot,dot,Fin.sum_univ_three]
    change _*0+_*0+(b x 2-toroidalAmplitude x (b x)*0)*φ x = b x 2*φ x
    ring
  have rhs : (∫ x, inner ℝ (poloidalCoefficient u.val x) (scalarTestField (angularTestMoment (curlTest τ)) x)) =
      -(∫ x, poloidalCoefficient u.val x*horizontalEuler φ x) := by
    rw [←integral_neg]; apply integral_congr_ae
    filter_upwards [scalarTestField_ae (angularTestMoment (curlTest τ))] with x hx
    rw [hx]; change (x 0*(curlTest τ x) 1-x 1*(curlTest τ x) 0)*_ = _
    rw [curlTest_apply,horizontalEuler_apply]
    have h₀ : (fun y => τ y 0) = (0 : E 3 → ℝ) := rfl
    have h₁ : (fun y => τ y 1) = (0 : E 3 → ℝ) := rfl
    have h₂ : (fun y => τ y 2) = (φ : E 3 → ℝ) := rfl
    simp [curl3,h₀,h₁,h₂,spatialPartial,partialTest_value]; ring
  linarith only [h,lhs,rhs]

/-- Two global axial representatives of the same field have the same physical
conductor restriction. Smooth conductor observations are dense in its weighted L² space. -/
theorem conductor_axial_identification {G : Set (E 3)} (geo : Geometry G) {b : Field} (hd : Solenoidal b)
    {w z : ScalarField}
    (hw : ∀ φ, (∫ x, w x*horizontalEuler φ x) = -(∫ x, b x 2*φ x))
    (hz : ∀ φ, (∫ x, z x*horizontalEuler φ x) = -(∫ x, b x 2*φ x)) :
    conductorPotential geo w = conductorPotential geo z := by
  apply ext_inner_left ℝ
  intro v
  let S := {q : ConductorPivot G | inner ℝ q (conductorPotential geo w) = inner ℝ q (conductorPotential geo z)}
  have hs : IsClosed S := isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  refine closure_minimal (t := S) ?_ hs (conductor_smooth_probes_dense geo v)
  rintro q ⟨g,hg,hk,hsupp,hq⟩
  change inner ℝ q (conductorPotential geo w) = inner ℝ q (conductorPotential geo z)
  rw [conductorPotential_smooth_pair geo w q hsupp hq,conductorPotential_smooth_pair geo z q hsupp hq]
  obtain ⟨F,_,h⟩ := poloidal_inverse_curl_test hg hk (meridianProbe_vanishes_off geo hsupp) geo.isOpen.measurableSet
  exact (h b w hd hw).symm.trans (h b z hd hz)

/-- The evolving conductor potential in Faraday's time equation is exactly the
restriction of the energy jet whose curl is the full meridional magnetic field.
This identification holds at every nonnegative time. -/
theorem solution_identified_poloidal_evolution {G : Set (E 3)} (geo : Geometry G)
    {a M L : ℝ} (ha : 0 < a) (hab : a ≤ M) (hL : 0 ≤ L) {c : Coefficients}
    (hc : Admissible G c a M L) {B J} (sol : Solution G c B J) (hs : Axisymmetric (B 0)) :
    ∃ u : ℝ → poloidalEnergySpace, ContinuousOn u (Ici 0) ∧
      (∀ t ≥ 0, cylindricalCurl (u t) = meridionalProjection (B t)) ∧
      ∀ T > (0:ℝ), let q := fun t => conductorPotential geo (poloidalCoefficient (u t).val)
        let e := poloidalTimeSource geo c B J
        MemLp e 2 (volume.restrict (Ioc 0 T)) ∧ AbsolutelyContinuousOnInterval q 0 T ∧
          ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt q (e t) t := by
  obtain ⟨P,_,_,hP⟩ := cylindrical_energy_potential_operator
  obtain ⟨w,_,hw,he⟩ := solution_poloidal_pivot_derivative geo ha hab hL hc sol
  have hcurl (t) (ht : 0 ≤ t) := recovered_curl_eq_full_meridional
    (solution_preserves_initial_symmetry geo ha hab hL hc sol hs ht)
    (solution_vacuumInitial geo.isOpen.measurableSet sol ht).1 (hP (B t))
  let q := fun t => conductorPotential geo (poloidalCoefficient (P (B t)).val)
  have hq (t) (ht : 0 ≤ t) : conductorPotential geo (w t) = q t :=
    conductor_axial_identification geo (solution_vacuumInitial geo.isOpen.measurableSet sol ht).1
      (hw t) (poloidal_coefficient_axial (hcurl t ht))
  refine ⟨fun t => P (B t),P.continuous.comp_continuousOn sol.continuous,hcurl,?_⟩
  intro T hT
  obtain ⟨hm,hac,hd⟩ := he T hT
  refine ⟨hm,?_,?_⟩
  · exact hac.congr (fun t ht => hq t ((uIcc_of_le hT.le ▸ ht : t ∈ Icc 0 T).1))
  · filter_upwards [hd,ae_restrict_mem measurableSet_Ioc] with t ht hmem
    have hn : (fun s => conductorPotential geo (w s)) =ᶠ[𝓝 t] q :=
      (lt_mem_nhds hmem.1).mono (fun s hs => hq s hs.le)
    exact ht.congr_of_eventuallyEq hn.symm

/-- Restriction of an energy jet to the conductor records the coefficient of
the azimuthal generator in the conductor's weighted scalar space. -/
def poloidalRestriction {G : Set (E 3)} (geo : Geometry G) : PoloidalJet →L[ℝ] ConductorPivot G :=
  (conductorProbeLift geo.isOpen.measurableSet).toContinuousLinearMap.adjoint.comp
    ((boundedAzimuthalLift geo.isOpen.measurableSet geo.bounded).comp poloidalCoefficient)

theorem poloidalRestriction_ae {G : Set (E 3)} (geo : Geometry G) (v : PoloidalJet) :
    (fun x => poloidalRestriction geo v (squareCoordinates x)) =ᵐ[volume.restrict G] poloidalCoefficient v := by
  let g := fun p : ℝ × ℝ => v 2 (Real.sqrt p.1,p.2)/Real.sqrt (Real.sqrt p.1)
  have hm : Measurable g := ((Lp.stronglyMeasurable (v 2)).measurable.comp
    ((Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd).measurable).div
      (Real.continuous_sqrt.comp (Real.continuous_sqrt.comp continuous_fst)).measurable
  let w := poloidalCoefficient v
  let V := boundedAzimuthalLift geo.isOpen.measurableSet geo.bounded w
  have hw : w =ᵐ[volume] fun x => g (squareCoordinates x) := poloidalCoefficient_ae v
  have hV := boundedAzimuthalLift_ae geo.isOpen.measurableSet geo.bounded w
  have hi : MemLp g 2 (conductorPivotMeasure G) := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    apply (conductorPivot_integrable G (hm.pow_const 2)).mpr
    apply ((memLp_two_iff_integrable_sq_norm (Lp.memLp V).aestronglyMeasurable).mp (Lp.memLp V)).integrableOn.congr
    filter_upwards [ae_restrict_of_ae (s := G) hV,ae_restrict_of_ae (s := G) hw,ae_restrict_mem geo.isOpen.measurableSet]
      with x hx hy hG
    change V x = _ at hx
    simp [hx,indicator_of_mem hG,hy,norm_smul,mul_pow,rotationGenerator_norm_sq,Real.norm_eq_abs,sq_abs,mul_comm]
  let q := hi.toLp g
  have hh : (fun x => q (squareCoordinates x)) =ᵐ[volume.restrict G] w := by
    filter_upwards [conductorDensity_ae.mp ((conductor_measure_preserving G).quasiMeasurePreserving.ae hi.coeFn_toLp),
      ae_restrict_of_ae (s := G) hw] with x hx hy
    exact hx.trans hy.symm
  have he : conductorProbeLift geo.isOpen.measurableSet q = V := by
    apply Lp.ext
    filter_upwards [conductorProbe_ae geo.isOpen.measurableSet q,hV,(ae_restrict_iff' geo.isOpen.measurableSet).mp hh] with x hx hy hz
    change conductorProbe geo.isOpen.measurableSet q x = _
    change V x = _ at hy
    rw [hx,hy,conductorProbeFun]
    by_cases h : x ∈ G <;> simp [h,hz]
  have hq : poloidalRestriction geo v = q := by
    apply ext_inner_left ℝ; intro z
    change inner ℝ z ((conductorProbeLift geo.isOpen.measurableSet).toContinuousLinearMap.adjoint V) = _
    rw [ContinuousLinearMap.adjoint_inner_right,←he]
    exact (conductorProbeLift geo.isOpen.measurableSet).inner_map_map z q
  rwa [hq]

theorem poloidalRestriction_lift {G : Set (E 3)} (geo : Geometry G) (v : PoloidalJet) :
    conductorProbeLift geo.isOpen.measurableSet (poloidalRestriction geo v) =
      boundedAzimuthalLift geo.isOpen.measurableSet geo.bounded (poloidalCoefficient v) := by
  apply Lp.ext
  filter_upwards [conductorProbe_ae geo.isOpen.measurableSet (poloidalRestriction geo v),
    boundedAzimuthalLift_ae geo.isOpen.measurableSet geo.bounded (poloidalCoefficient v),
    (ae_restrict_iff' geo.isOpen.measurableSet).mp (poloidalRestriction_ae geo v)] with x hx hy hz
  change conductorProbe geo.isOpen.measurableSet _ x = _
  rw [hx,hy,conductorProbeFun]
  by_cases h : x ∈ G <;> simp [h,hz]

/-- The spatial and temporal positive-part tests agree under conductor restriction. -/
theorem poloidalRestriction_posPart {G : Set (E 3)} (geo : Geometry G) (v : PoloidalJet) :
    poloidalRestriction geo (positivePoloidalJet v) = Lp.posPart (poloidalRestriction geo v) := by
  apply Lp.ext
  apply (ae_map_iff squareCoordinates_continuous.measurable.aemeasurable
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable)).mpr
  apply conductorDensity_ae.mpr
  filter_upwards [poloidalRestriction_ae geo v,poloidalRestriction_ae geo (positivePoloidalJet v),
    ae_restrict_of_ae (s := G) (poloidalCoefficient_ae v),ae_restrict_of_ae (s := G) (poloidalCoefficient_ae (positivePoloidalJet v)),
    conductorDensity_ae.mp ((conductor_measure_preserving G).quasiMeasurePreserving.ae (Lp.coeFn_posPart (poloidalRestriction geo v))),
    ae_restrict_of_ae (s := G) (radiusHeight_quasi.ae (positivePoloidalJet_ae v 2)),
    ae_restrict_of_ae (s := G) (radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet))] with x hw hp hz hq ht hpos hρ
  let y := radiusHeight x
  have hr : 0 < Real.sqrt y.1 := Real.sqrt_pos.mpr hρ
  change (positivePoloidalJet v 2) y = positiveIndicator (Real.sqrt y.1*(v 2 y))*v 2 y at hpos
  change poloidalRestriction geo (positivePoloidalJet v) (squareCoordinates x) = Lp.posPart (poloidalRestriction geo v) (squareCoordinates x)
  rw [hp,hq,ht,hw,hz]; change (positivePoloidalJet v 2 y)/Real.sqrt y.1 = max (v 2 y/Real.sqrt y.1) 0
  rw [hpos]
  by_cases h : 0 < v 2 y
  · simp [positiveIndicator,mul_pos hr h,max_eq_left (div_nonneg h.le hr.le)]
  · simp [positiveIndicator,not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt h)),
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hr.le)]

/-- The same global positive jet supplies the conductor Faraday pairing and the
time derivative of its unaveraged positive energy. -/
theorem solution_identified_positive_test {G : Set (E 3)} (geo : Geometry G)
    {a M L : ℝ} (ha : 0 < a) (hab : a ≤ M) (hL : 0 ≤ L) {c : Coefficients}
    (hc : Admissible G c a M L) {B J} (sol : Solution G c B J) (hs : Axisymmetric (B 0)) :
    ∃ u : ℝ → poloidalEnergySpace, (∀ t ≥ 0, cylindricalCurl (u t) = meridionalProjection (B t)) ∧
      ∀ T > (0:ℝ), ∀ (H : PoloidalJet) (d : ℝ → ℝ), ContDiff ℝ 1 d →
        let R := poloidalRestriction geo
        let z := fun t => (u t).val-d t • H
        let p := fun t => positivePoloidalJet (z t)
        AbsolutelyContinuousOnInterval (fun t => positiveEnergy (R (z t))) 0 T ∧
          positiveEnergy (R (z T))-positiveEnergy (R (z 0)) = ∫ t in Ioc 0 T,
            emfPair G c B J (boundedAzimuthalLift geo.isOpen.measurableSet geo.bounded (poloidalCoefficient (p t))) t -
              deriv d t*inner ℝ (R (p t)) (R H) := by
  obtain ⟨u,_,hcurl,hu⟩ := solution_identified_poloidal_evolution geo ha hab hL hc sol hs
  refine ⟨u,hcurl,?_⟩
  intro T hT H d hd
  let R := poloidalRestriction geo
  let z := fun t => (u t).val-d t • H
  let p := fun t => positivePoloidalJet (z t)
  obtain ⟨_,hac,he⟩ := hu T hT
  change AbsolutelyContinuousOnInterval (fun t => R (u t).val) 0 T at hac
  change ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt (fun t => R (u t).val) _ t at he
  have h := unaveraged_positive_energy hT.le hac he (R H) hd
  have hR (t) : R (z t) = R (u t).val-d t • R H := by simp [z]
  change AbsolutelyContinuousOnInterval (fun t => positiveEnergy (R (z t))) 0 T ∧ _
  refine ⟨by simpa only [hR] using h.1,?_⟩
  rw [hR,hR,h.2]; apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono (show Ioc (0:ℝ) T ⊆ Ici 0 from fun _ ht => ht.1.le) (le_refl volume))
    (poloidalTimeSource_pair geo ha hL hc B J)] with t ht
  change inner ℝ (Lp.posPart (R (u t).val-d t • R H)) (poloidalTimeSource geo c B J t-deriv d t • R H) = _
  rw [←hR,←poloidalRestriction_posPart,inner_sub_right,real_inner_smul_right,ht,poloidalRestriction_lift]

/-- The global transmission barrier and the physical current act on the same
positive part. The conductor source appears in a one-sided comparison for
either sign of the solution, allowing arbitrary spatial coefficients in its bounds. -/
theorem solution_spatial_transmission_comparison {G : Set (E 3)} (geo : Geometry G)
    {a M L R : ℝ} (ha : 0 < a) (hab : a ≤ M) (hL : 0 ≤ L) (hR : 0 ≤ R)
    {c : Coefficients} (hc : Admissible G c a M L) {B J} (sol : Solution G c B J) (hs : Axisymmetric (B 0)) :
    ∃ (k d rate : ℝ) (H : poloidalEnergySpace) (u : ℝ → poloidalEnergySpace), 0 < k ∧ 0 < d ∧ 0 < rate ∧
      RepresentsPoloidalJet (fun y => transmissionBarrier k d y.1 y.2) H.val ∧
      (∀ t ≥ 0, cylindricalCurl (u t) = meridionalProjection (B t)) ∧
      ∀ (D : Set (ℝ × ℝ)) (η b v : ℝ × ℝ → ℝ), MeasurableSet D →
        (∀ y ∈ D, y ∈ meridianHalf ∧ y.1^2+y.2^2 ≤ R^2) →
        AEStronglyMeasurable η (volume.restrict D) → AEStronglyMeasurable b (volume.restrict D) →
        AEStronglyMeasurable v (volume.restrict D) →
        (∀ᵐ y ∂volume.restrict D, a ≤ η y ∧ |b y| ≤ L ∧ |v y| ≤ L) →
        ∃ g : MeridianL2, (g =ᵐ[volume.restrict meridianHalf] fun y => Real.sqrt y.1*
          D.indicator (poloidalComparisonSource η b v rate (fun z => transmissionBarrier k d z.1 z.2)) y) ∧
          ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ (s h : ℝ), 0 ≤ h →
            let p := positivePoloidalJet (s • (u t).val-h • H.val)
            p ∈ positivePoloidalTests ∧
              2*Real.pi*(poloidalJetPair p p+h*inner ℝ g (p 2)) ≤
                s*inner ℝ (J t) (conductorProbeLift geo.isOpen.measurableSet (poloidalRestriction geo p)) := by
  obtain ⟨k,d,rate,hk,hd,hr,_,H,hH,hcomp⟩ := exists_poloidal_energy_comparison ha hL hR
  have hE := smooth_poloidal_energy_density ((transmissionBarrier_smooth hk hd).of_le (by norm_num)) hH
  obtain ⟨P,_,_,hP⟩ := cylindrical_energy_potential_operator
  refine ⟨k,d,rate,⟨H,hE⟩,fun t => P (B t),hk,hd,hr,hH,fun t ht =>
    recovered_curl_eq_full_meridional (solution_preserves_initial_symmetry geo ha hab hL hc sol hs ht)
      (solution_vacuumInitial geo.isOpen.measurableSet sol ht).1 (hP _),?_⟩
  intro D η b v hD hdom hη hb hv hco
  obtain ⟨g,hg,hcmp⟩ := hcomp D η b v hD hdom hη hb hv hco
  refine ⟨g,hg,?_⟩
  filter_upwards [sol.graph,ae_restrict_mem measurableSet_Ici] with t hj ht
  intro s h hh
  let z := s • (P (B t)).val-h • H
  let p := positivePoloidalJet z
  have hpos := poloidal_difference_positive_test (poloidalEnergySpace.smul_mem s (P (B t)).property)
    (poloidalEnergySpace.smul_mem h hE)
  have hsub : positivePoloidalTests ⊆ signedPoloidalTests := closure_mono (by
    rintro q ⟨f,hd,hk,hs,_,hq⟩; exact ⟨f,hd,hk,hs,hq⟩)
  let q : poloidalEnergySpace := ⟨p,hsub hpos.1⟩
  have hJ := energy_poloidal_ampere geo hj (solution_preserves_initial_symmetry geo ha hab hL hc sol hs ht) q
  rw [←hP (B t),cylindricalCurl_pair] at hJ
  have htest : poloidalJetPair z p = poloidalJetPair p p := hpos.2
  have hz : poloidalJetPair z p = s*poloidalJetPair (P (B t)).val p-h*poloidalJetPair H p := by
    simp [poloidalJetPair,z,inner_sub_left,real_inner_smul_left,Finset.mul_sum,Finset.sum_sub_distrib]
  refine ⟨hpos.1,?_⟩
  change 2*Real.pi*(poloidalJetPair p p+h*inner ℝ g (p 2)) ≤ s*inner ℝ (J t) _
  rw [poloidalRestriction_lift,←hJ]
  change _ ≤ s*(2*Real.pi*poloidalJetPair (P (B t)).val p)
  calc
    _ ≤ 2*Real.pi*(poloidalJetPair p p+h*poloidalJetPair H p) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (hcmp p hpos.1) hh) _) (by positivity)
    _ = _ := by rw [←htest,hz]; ring

/-- The physical radial moment and vertical magnetic field recover the derivative
components of the same cylindrical jet on the full space. -/
theorem recovered_poloidal_moments {b : Field} {u : poloidalEnergySpace} (hb : cylindricalCurl u = meridionalProjection b) :
    ∀ᵐ x ∂volume, let y := radiusHeight x
      horizontalMoment x (b x) = -y.1*(u.val 1 y)/Real.sqrt y.1 ∧
      b x 2 = (u.val 0 y+u.val 2 y)/Real.sqrt y.1 := by
  let v := meridionalCurl u.val
  have h0 : (v 0 : MeridianL2) =ᵐ[volume.restrict meridianHalf] fun y => -u.val 1 y := Lp.coeFn_neg _
  have h1 : (v 1 : MeridianL2) =ᵐ[volume.restrict meridianHalf] fun y => u.val 0 y+u.val 2 y := Lp.coeFn_add ..
  have hv := meridianLiftField_ae v
  change cylindricalCurl u =ᵐ[volume] _ at hv; rw [hb] at hv
  filter_upwards [hv,meridionalProjection_ae b,radiusHeight_quasi.ae h0,radiusHeight_quasi.ae h1,
    radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)] with x hx hpart hr hz hpos
  let y := radiusHeight x
  have hp : 0 < y.1 := hpos
  have hρ : y.1^2 = (x 0)^2+(x 1)^2 := Real.sq_sqrt (rhoSquared3_nonneg x)
  have hM : horizontalMoment x (b x-azimuthalPart x (b x)) = horizontalMoment x (b x) := by
    simp [horizontalMoment,azimuthalPart,unitCavityField,div_eq_mul_inv]; ring
  have hZ : (b x-azimuthalPart x (b x)) 2 = b x 2 := by simp [azimuthalPart,unitCavityField]
  rw [←hM,←hZ,←hpart,hx]
  change x 0*(x 0/y.1*v 0 y/Real.sqrt y.1)+x 1*(x 1/y.1*v 0 y/Real.sqrt y.1) =
    -y.1*(u.val 1 y)/Real.sqrt y.1 ∧ v 1 y/Real.sqrt y.1 = (u.val 0 y+u.val 2 y)/Real.sqrt y.1
  change v 0 y = -u.val 1 y at hr; change v 1 y = u.val 0 y+u.val 2 y at hz
  rw [hr,hz]; refine ⟨?_,rfl⟩
  field_simp [hp.ne',(Real.sqrt_pos.mpr hp).ne']; nlinarith only [congrArg (·*(u.val 1 y)) hρ]

/-- The conductor time source tested on an energy jet has the physical drift
and azimuthal current with their signs. Angular velocity cancels from this
poloidal equation for every admissible finite-energy solution. -/
theorem solution_poloidal_transport_source {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hab : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L)
    {B J} (sol : Solution G c B J) (hs : Axisymmetric (B 0)) :
    ∃ u : ℝ → poloidalEnergySpace, (∀ t ≥ 0, cylindricalCurl (u t) = meridionalProjection (B t)) ∧
      ∀ T > (0:ℝ), let q := fun t => poloidalRestriction geo (u t).val
        AbsolutelyContinuousOnInterval q 0 T ∧ ∀ᵐ t ∂volume.restrict (Ioc 0 T),
          HasDerivAt q (poloidalTimeSource geo c B J t) t ∧ ∀ p : PoloidalJet,
            inner ℝ (poloidalRestriction geo p) (poloidalTimeSource geo c B J t) =
              -(∫ x in G, let y := radiusHeight x
                poloidalCoefficient p x * ((c.vz (t,x)*y.1*((u t).val 1 y)+
                  c.a (t,x)*y.1^2*((u t).val 0 y+(u t).val 2 y))/Real.sqrt y.1+
                  c.eta (t,x)*toroidalAmplitude x (J t x))) := by
  obtain ⟨u,_,hcurl,hu⟩ := solution_identified_poloidal_evolution geo ha hab hL hc sol hs
  refine ⟨u,hcurl,?_⟩
  intro T hT
  obtain ⟨_,hac,hd⟩ := hu T hT
  refine ⟨hac,?_⟩
  filter_upwards [hd,ae_restrict_mem measurableSet_Ioc,ae_mono (Measure.restrict_mono
    (show Ioc (0:ℝ) T ⊆ Ici 0 from fun _ ht => ht.1.le) (le_refl volume))
    (poloidalTimeSource_pair geo ha hL hc B J)] with t hder ht hp
  refine ⟨hder,fun p => ?_⟩
  rw [hp,poloidalRestriction_lift,emfPair,←integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := G) (boundedAzimuthalLift_ae geo.isOpen.measurableSet geo.bounded (poloidalCoefficient p)),
    ae_restrict_mem geo.isOpen.measurableSet,ae_restrict_of_ae (s := G) (recovered_poloidal_moments (hcurl t ht.1.le))] with x hx hG hm
  have hB := hm.1; have hZ := hm.2
  have hvel : inner ℝ (cross3 (c.velocity t x) (B t x)) (rotationGenerator x) =
      c.vz (t,x)*horizontalMoment x (B t x)-c.a (t,x)*rhoSquared3 x*B t x 2 := by
    simp [inner_eq_dot,dot,Fin.sum_univ_three,rotationGenerator,cross3,Coefficients.velocity,horizontalMoment,rhoSquared3]; ring
  have hJ : inner ℝ (J t x) (rotationGenerator x) = toroidalAmplitude x (J t x) := by
    simp [inner_eq_dot,dot,Fin.sum_univ_three,rotationGenerator,toroidalAmplitude]; ring
  have hr : (radiusHeight x).1^2 = rhoSquared3 x := Real.sq_sqrt (rhoSquared3_nonneg x)
  rw [hx,indicator_of_mem hG,real_inner_smul_right,inner_sub_left,real_inner_smul_left,hvel,hJ,hB,hZ,←hr]
  ring

end Cowling.Weak
