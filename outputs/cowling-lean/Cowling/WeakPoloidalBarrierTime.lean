module
public import Cowling.WeakPoloidalIdentification
public import Cowling.WeakEnergy

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Cowling.Weak

/-- The positive-radius conductor section includes points from every meridian
component and makes no choices of traces on the vacuum walls. -/
def poloidalConductor (G : Set (E 3)) : Set (ℝ × ℝ) :=
  meridianHalf ∩ (fun y : ℝ × ℝ => meridianSection (y.1^2,y.2)) ⁻¹' G

theorem poloidalConductor_open {G : Set (E 3)} (geo : Geometry G) : IsOpen (poloidalConductor G) := by
  apply isOpen_meridianHalf.inter (geo.isOpen.preimage _)
  unfold meridianSection
  fun_prop

theorem poloidalConductor_radius {G : Set (E 3)} (geo : Geometry G) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ poloidalConductor G, y.1^2+y.2^2 ≤ R^2 := by
  obtain ⟨R,hR,h⟩ := geo.bounded.exists_pos_norm_le
  refine ⟨R,hR.le,fun y hy => ?_⟩
  have hr : 0 < y.1 := hy.1
  have hb := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr (h _ hy.2)
  simpa [norm3_sq,meridianSection,Real.sqrt_sq hr.le] using hb

/-- The conductor pivot inner product of two restrictions is the physical
cylindrical integral of their angular jet components. -/
theorem poloidal_restriction_inner {G : Set (E 3)} (geo : Geometry G) (u v : PoloidalJet) :
    inner ℝ (poloidalRestriction geo u) (poloidalRestriction geo v) =
      2*Real.pi*∫ y in meridianHalf, (poloidalConductor G).indicator
        (fun y : ℝ × ℝ => y.1^2*(u 2 y)*(v 2 y)) y := by
  classical
  let R := poloidalRestriction geo
  let D := poloidalConductor G
  have hD := (poloidalConductor_open geo).measurableSet
  let f := D.indicator (fun y : ℝ × ℝ => y.1*(u 2 y)*(v 2 y))
  have hf : Measurable f := ((measurable_fst.mul (Lp.stronglyMeasurable _).measurable).mul (Lp.stronglyMeasurable _).measurable).indicator hD
  have hproj (x : E 3) (hr : 0 < (radiusHeight x).1) : radiusHeight x ∈ D ↔ x ∈ G := by
    have hρ : (radiusHeight x).1^2 = rhoSquared3 x := Real.sq_sqrt (rhoSquared3_nonneg x)
    change (radiusHeight x ∈ meridianHalf ∧ meridianSection ((radiusHeight x).1^2,x 2) ∈ G) ↔ _
    rw [hρ,and_iff_right (show radiusHeight x ∈ meridianHalf from hr)]
    exact squareCoordinates_mem_conductor geo x
  have hp : inner ℝ (R u) (R v) = ∫ x, f (radiusHeight x) := by
    rw [L2.inner_def]
    change (∫ y, (R v y)*(R u y) ∂conductorPivotMeasure G) = _
    rw [conductorPivot_integral G (f := fun y => R v y*R u y) ((Lp.stronglyMeasurable _).measurable.mul (Lp.stronglyMeasurable _).measurable),
      ← integral_indicator geo.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' geo.isOpen.measurableSet).mp (poloidalRestriction_ae geo u),
      (ae_restrict_iff' geo.isOpen.measurableSet).mp (poloidalRestriction_ae geo v),
      poloidalCoefficient_ae u,poloidalCoefficient_ae v,radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet)]
      with x hu hv h₁ h₂ hr
    have hpos : 0 < (radiusHeight x).1 := hr
    have h := hproj x hpos
    by_cases hx : x ∈ G
    · simp only [f,indicator_of_mem hx,indicator_of_mem (h.mpr hx)]
      change rhoSquared3 x*((R v (squareCoordinates x))*(R u (squareCoordinates x))) = _
      rw [hv hx,hu hx,h₁,h₂,←show (radiusHeight x).1^2 = rhoSquared3 x from Real.sq_sqrt (rhoSquared3_nonneg x)]
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
      ring_nf; rw [Real.sq_sqrt hpos.le]; ring
    · simp [f,hx,mt h.mp hx]
  rw [hp,←integral_map radiusHeight_continuous.measurable.aemeasurable hf.aestronglyMeasurable,radiusHeight_volume_map,
    integral_smul_measure,integral_withDensity_eq_integral_toReal_smul (f := fun y : ℝ × ℝ => ENNReal.ofReal y.1) (ENNReal.measurable_ofReal.comp measurable_fst)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*Real.pi),smul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem isOpen_meridianHalf.measurableSet] with y hy
  rw [ENNReal.toReal_ofReal (show 0 ≤ y.1 from le_of_lt hy),smul_eq_mul]
  by_cases h : y ∈ D <;> simp [f,show poloidalConductor G = D from rfl,h,pow_two,mul_assoc]

/-- For vanishing meridional flow, the spatial transmission supersolution
dominates the conductor pivot pairing at a strictly positive rate. -/
theorem geometry_poloidal_diffusion_barrier {G : Set (E 3)} (geo : Geometry G) {a : ℝ} (ha : 0 < a) :
    ∃ k c rate : ℝ, ∃ H : poloidalEnergySpace, 0 < k ∧ 0 < c ∧ 0 < rate ∧
      RepresentsPoloidalJet (fun y => transmissionBarrier k c y.1 y.2) H.val ∧
      ∀ p ∈ positivePoloidalTests, 0 ≤ poloidalJetPair H.val p ∧ rate*inner ℝ (poloidalRestriction geo H.val) (poloidalRestriction geo p) ≤
        a*(2*Real.pi)*poloidalJetPair H.val p := by
  obtain ⟨R,hR,hr⟩ := poloidalConductor_radius geo
  obtain ⟨k,c,rate,hk,hc,hd,_,H,hrep,hcomp⟩ := exists_poloidal_energy_comparison ha (le_refl (0:ℝ)) hR
  have hE := smooth_poloidal_energy_density ((transmissionBarrier_smooth hk hc).of_le (by norm_num)) hrep
  let D := poloidalConductor G
  obtain ⟨g,hg,hbound⟩ := hcomp D (fun _ => a) 0 0 (poloidalConductor_open geo).measurableSet
    (fun y hy => ⟨hy.1,hr y hy⟩) aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (ae_of_all _ (fun _ => by simp))
  refine ⟨k,c,rate,⟨H,hE⟩,hk,hc,hd,hrep,?_⟩
  intro p hp
  constructor
  · obtain ⟨g₀,h₀,hb₀⟩ := hcomp ∅ (fun _ => a) 0 0 MeasurableSet.empty
      (by simp) aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const (by simp)
    have hz : g₀ = 0 := by
      apply Lp.ext
      filter_upwards [h₀,Lp.coeFn_zero ℝ 2 (volume.restrict meridianHalf)] with y hy hz
      rw [hy,hz]; simp
    simpa only [hz,inner_zero_left] using hb₀ p hp
  have he : inner ℝ g (p 2) = (rate/a) * ∫ y in meridianHalf,
      D.indicator (fun y : ℝ × ℝ => y.1^2*(H 2 y)*(p 2 y)) y := by
    rw [L2.inner_def,←integral_const_mul]; apply integral_congr_ae
    filter_upwards [hg,hrep 2,ae_restrict_mem isOpen_meridianHalf.measurableSet] with y hy hH hpos
    have hr' : 0 < y.1 := hpos
    change H 2 y = transmissionBarrier k c y.1 y.2 / Real.sqrt y.1 at hH
    change (p 2 y)*(g y) = _
    rw [hy]
    by_cases hm : y ∈ D
    · simp only [indicator_of_mem hm,poloidalComparisonSource,Pi.zero_apply,zero_mul,sub_zero,hH]
      field_simp [ha.ne',(Real.sqrt_pos.mpr hr').ne']
      ring_nf; rw [Real.sq_sqrt hr'.le]; ring
    · simp [hm]
  have h := hbound p hp
  rw [he] at h
  rw [poloidal_restriction_inner]
  change rate*(2*Real.pi*_) ≤ a*(2*Real.pi)*poloidalJetPair H p
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ a*(2*Real.pi) by positivity)
  convert h' using 1; field_simp; ring

/-- The square of this positive spatial multiplier removes a fixed diffusivity
profile from the conductor time pairing. Its normalization makes multiplication
a contraction on the conductor pivot. -/
structure PoloidalDiffusionScale where
  value : ℝ × ℝ → ℝ
  measurable : Measurable value
  bounds : ∀ y, value y ∈ Ioc 0 1

/-- On this interval the diffusivity has one spatial profile and a measurable
time factor bounded below by the barrier parameter. The meridional velocity
vanishes. Differential rotation is unrestricted. -/
def PoloidalDiffusionScale.MatchesOn (w : PoloidalDiffusionScale) (G : Set (E 3)) (v : Coefficients) (a s T : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc s T), ∃ d ≥ a, ∀ᵐ x ∂volume.restrict G,
    v.eta (t,x)*(w.value (squareCoordinates x))^2 = d ∧ v.a (t,x) = 0 ∧ v.vz (t,x) = 0

def PoloidalDiffusionScale.pivotMap (w : PoloidalDiffusionScale) (G : Set (E 3)) :
    ConductorPivot G →L[ℝ] ConductorPivot G :=
  scalarMultiplier w.value w.measurable.aestronglyMeasurable zero_le_one
    (ae_of_all _ (fun y => (abs_of_pos (w.bounds y).1).symm ▸ (w.bounds y).2))

theorem PoloidalDiffusionScale.pivotMap_ae (w : PoloidalDiffusionScale) {G : Set (E 3)} (q : ConductorPivot G) :
    w.pivotMap G q =ᵐ[conductorPivotMeasure G] fun y => w.value y*q y :=
  multiplyL2_ae w.value q w.measurable.aestronglyMeasurable
    (ae_of_all _ (fun y => (abs_of_pos (w.bounds y).1).symm ▸ (w.bounds y).2))

theorem PoloidalDiffusionScale.posPart (w : PoloidalDiffusionScale) {G : Set (E 3)} (q : ConductorPivot G) :
    Lp.posPart (w.pivotMap G q) = w.pivotMap G (Lp.posPart q) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart (w.pivotMap G q),w.pivotMap_ae q,w.pivotMap_ae (Lp.posPart q),Lp.coeFn_posPart q]
    with y h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_max_of_nonneg _ _ (w.bounds y).1.le,mul_zero]

theorem PoloidalDiffusionScale.energy_zero (w : PoloidalDiffusionScale) {G : Set (E 3)} (q : ConductorPivot G) :
    positiveEnergy (w.pivotMap G q) = 0 ↔ positiveEnergy q = 0 := by
  have hz (v : ConductorPivot G) : positiveEnergy v = 0 ↔ Lp.posPart v = 0 := by simp [positiveEnergy]
  rw [hz,hz,w.posPart]
  constructor
  · intro he
    apply Lp.ext
    have h := w.pivotMap_ae (Lp.posPart q)
    rw [he] at h
    filter_upwards [h,Lp.coeFn_zero ℝ 2 (conductorPivotMeasure G)] with y hy hz
    exact ((mul_eq_zero.mp (hy.symm.trans hz)).resolve_left (w.bounds y).1.ne').trans hz.symm
  · intro h; rw [h,map_zero]

theorem PoloidalDiffusionScale.inner_pair (w : PoloidalDiffusionScale) {G : Set (E 3)} (q e : ConductorPivot G) :
    inner ℝ (w.pivotMap G q) (w.pivotMap G e) = inner ℝ (w.pivotMap G (w.pivotMap G q)) e := by
  simp only [L2.inner_def]; apply integral_congr_ae
  filter_upwards [w.pivotMap_ae q,w.pivotMap_ae e,w.pivotMap_ae (w.pivotMap G q)] with y hq he hqq
  simp only [Real.inner_apply,hqq,hq,he]; ring

theorem PoloidalDiffusionScale.inner_le (w : PoloidalDiffusionScale) {G : Set (E 3)} {q b : ConductorPivot G}
    (hb : ∀ᵐ y ∂conductorPivotMeasure G, 0 ≤ b y) :
    inner ℝ (w.pivotMap G (Lp.posPart q)) (w.pivotMap G b) ≤ inner ℝ (Lp.posPart q) b := by
  simp only [L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) _
  filter_upwards [w.pivotMap_ae (Lp.posPart q),w.pivotMap_ae b,Lp.coeFn_posPart q,hb] with y hq h₁ h₂ h₃
  simp only [Real.inner_apply,hq,h₁,h₂]
  exact mul_le_mul (mul_le_of_le_one_left (le_max_right ..) (w.bounds y).2)
    (mul_le_of_le_one_left h₃ (w.bounds y).2)
    (mul_nonneg (w.bounds y).1.le h₃) (le_max_right ..)

theorem conductor_transmission_barrier_nonneg {G : Set (E 3)} (geo : Geometry G) {H : PoloidalJet}
    {k c : ℝ} (hk : 0 < k) (hc : 0 < c) (hrep : RepresentsPoloidalJet (fun y => transmissionBarrier k c y.1 y.2) H) :
    ∀ᵐ y ∂conductorPivotMeasure G, 0 ≤ poloidalRestriction geo H y := by
  change ∀ᵐ y ∂(conductorDensity G).map squareCoordinates, 0 ≤ poloidalRestriction geo H y
  rw [ae_map_iff squareCoordinates_continuous.measurable.aemeasurable
    (measurableSet_le measurable_const (Lp.stronglyMeasurable _).measurable),conductorDensity_ae]
  filter_upwards [poloidalRestriction_ae geo H,ae_restrict_of_ae (s := G) (poloidalCoefficient_ae H),
    ae_restrict_of_ae (s := G) (radiusHeight_quasi.ae (hrep 2)),
    ae_restrict_of_ae (s := G) (radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet))] with x h₁ h₂ h₃ h₄
  let y := radiusHeight x
  have hr : 0 < y.1 := h₄
  have hp : 0 < weakPoloidalBarrier k y.1 := div_pos (Real.rpow_pos_of_pos (baseBarrier_pos hk hr) _) hr
  have hq : 0 < exteriorProfile c y.1 y.2 := by unfold exteriorProfile; positivity
  change H 2 y = transmissionBarrier k c y.1 y.2 / Real.sqrt y.1 at h₃
  rw [h₁,h₂]
  change 0 ≤ H 2 y / Real.sqrt y.1
  rw [h₃,transmissionBarrier,parallelSum]; positivity

/-- At zero meridional velocity a fixed spatial factor in diffusivity cancels
against the squared conductor multiplier in the physical Faraday pairing.
The time factor may vary measurably. -/
theorem poloidal_diffusion_time_pair {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ} {c : Coefficients}
    (ha : 0 < a) (hL : 0 ≤ L) (hc : Admissible G c a M L) (B J : ℝ → Field) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ (w : PoloidalDiffusionScale) (d : ℝ),
      (∀ᵐ x ∂volume.restrict G, c.eta (t,x)*(w.value (squareCoordinates x))^2 = d ∧ c.a (t,x) = 0 ∧ c.vz (t,x) = 0) →
      ∀ q : ConductorPivot G, inner ℝ (w.pivotMap G q) (w.pivotMap G (poloidalTimeSource geo c B J t)) =
        -d * inner ℝ (J t) (conductorProbeLift geo.isOpen.measurableSet q) := by
  filter_upwards [poloidalTimeSource_pair geo ha hL hc B J] with t ht
  intro w d hd q
  let S := w.pivotMap G
  have hw (v : ConductorPivot G) := conductorDensity_ae.mp ((conductor_measure_preserving G).quasiMeasurePreserving.ae (w.pivotMap_ae v))
  rw [w.inner_pair,ht,emfPair,L2.inner_def,←integral_const_mul,←integral_indicator geo.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [conductorProbe_ae geo.isOpen.measurableSet (S (S q)),conductorProbe_ae geo.isOpen.measurableSet q,
    (ae_restrict_iff' geo.isOpen.measurableSet).mp hd,(ae_restrict_iff' geo.isOpen.measurableSet).mp (hw q),
    (ae_restrict_iff' geo.isOpen.measurableSet).mp (hw (S q))] with x hq hp hcoef h₁ h₂
  change conductorProbeLift geo.isOpen.measurableSet (S (S q)) x = _ at hq
  change conductorProbeLift geo.isOpen.measurableSet q x = _ at hp
  by_cases h : x ∈ G
  · obtain ⟨hη,ha',hv⟩ := hcoef h
    simp only [conductorProbeFun,indicator_of_mem h] at hq hp
    rw [indicator_of_mem h,hq,hp,h₂ h,h₁ h,←hη]
    simp [cross3,Coefficients.velocity,rotationGenerator,inner_eq_dot,dot,Fin.sum_univ_three,ha',hv]
    ring
  · simp [h,hp,conductorProbeFun]

/-- The physical current paired with the positive part controls the global
positive energy and the barrier form, including all vacuum interfaces. -/
theorem poloidal_barrier_current {G : Set (E 3)} (geo : Geometry G) {b j : Field}
    (hg : CurlGraph G b j) (hr : Axisymmetric b) {u : poloidalEnergySpace}
    (hu : cylindricalCurl u = meridionalProjection b) (H : poloidalEnergySpace) (s d : ℝ) :
    let y := s • u.val-d • H.val
    let p := positivePoloidalJet y
    p ∈ positivePoloidalTests ∧ (2*Real.pi)*(poloidalJetPair p p+d*poloidalJetPair H.val p) =
      s*inner ℝ j (conductorProbeLift geo.isOpen.measurableSet (poloidalRestriction geo p)) := by
  let y := s • u.val - d • H.val
  let p := positivePoloidalJet y
  have htest := poloidal_difference_positive_test (poloidalEnergySpace.smul_mem s u.property)
    (poloidalEnergySpace.smul_mem d H.property)
  have hsub : positivePoloidalTests ⊆ signedPoloidalTests := closure_mono (by
    rintro w ⟨f,hf,hk,hs,_,h⟩; exact ⟨f,hf,hk,hs,h⟩)
  let v : poloidalEnergySpace := ⟨p,hsub htest.1⟩
  obtain ⟨P,_,_,hP⟩ := cylindrical_energy_potential_operator
  have hcurl := recovered_curl_eq_full_meridional hr hg.solenoidal (hP b)
  have h := (hP b v).trans (energy_poloidal_ampere geo hg hr v)
  rw [hcurl,←hu,cylindricalCurl_pair] at h
  change 2*Real.pi*poloidalJetPair u.val p = _ at h
  refine ⟨htest.1,?_⟩
  change (2*Real.pi)*(poloidalJetPair p p+d*poloidalJetPair H.val p) = _
  rw [poloidalRestriction_lift,←h]
  have hp := htest.2
  change poloidalJetPair y p = poloidalJetPair p p at hp
  have hy : poloidalJetPair y p = s*poloidalJetPair u.val p - d*poloidalJetPair H.val p := by
    simp [y,poloidalJetPair,inner_sub_left,real_inner_smul_left,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [←hp,hy]; ring

/-- On an interval with zero meridional flow and a fixed spatial diffusivity
profile, the weighted energy of the positive excess over the moving barrier
cannot increase. The comparison holds for both signs of the physical potential
and permits arbitrary measurable time factors and differential rotation. -/
theorem solution_diffusion_poloidal_barrier {G : Set (E 3)} (geo : Geometry G) {a : ℝ} (ha : 0 < a) :
    ∃ k c rate : ℝ, ∃ H : poloidalEnergySpace, 0 < k ∧ 0 < c ∧ 0 < rate ∧
      RepresentsPoloidalJet (fun y => transmissionBarrier k c y.1 y.2) H.val ∧
      (∀ p ∈ positivePoloidalTests, 0 ≤ poloidalJetPair H.val p) ∧
      ∀ {M L : ℝ} {v : Coefficients}, a ≤ M → 0 ≤ L → Admissible G v a M L →
      ∀ {B J}, Solution G v B J → Axisymmetric (B 0) →
      ∃ u : ℝ → poloidalEnergySpace, ContinuousOn u (Ici 0) ∧ (∀ t ≥ 0, cylindricalCurl (u t) = meridionalProjection (B t)) ∧
        ∀ (s T sign A : ℝ) (w : PoloidalDiffusionScale), 0 ≤ s → s ≤ T → 0 ≤ A → w.MatchesOn G v a s T →
          let R := poloidalRestriction geo
          positiveEnergy (w.pivotMap G (sign • R (u T).val - (A*Real.exp (-rate*(T-s))) • R H.val)) ≤
            positiveEnergy (w.pivotMap G (sign • R (u s).val - A • R H.val)) := by
  obtain ⟨k,c,rate,H,hk,hc,hr,hrep,hsp⟩ := geometry_poloidal_diffusion_barrier geo ha
  refine ⟨k,c,rate,H,hk,hc,hr,hrep,fun p hp => (hsp p hp).1,?_⟩
  intro M L v hM hL hv B J sol hsym
  obtain ⟨u,huc,hcurl,hu⟩ := solution_identified_poloidal_evolution geo ha hM hL hv sol hsym
  refine ⟨u,huc,hcurl,?_⟩
  intro s T sign A w hs hT hA hdiff
  let S := w.pivotMap G
  rcases eq_or_lt_of_le hT with rfl|hst
  · simp
  have ht : 0 < T := hs.trans_lt hst
  let R := poloidalRestriction geo
  let q t := R (u t).val
  let e := poloidalTimeSource geo v B J
  let m (t : ℝ) := A*Real.exp (-rate*(t-s))
  have hm : ContDiff ℝ 1 m := by dsimp [m]; fun_prop
  have hm' t : deriv m t = -rate*m t := by
    have h := ((((hasDerivAt_id' t).sub_const s).const_mul (-rate)).exp.const_mul A).deriv
    change deriv m t = _ at h
    rw [h]; dsimp [m]; ring
  have hm0 t : 0 ≤ m t := mul_nonneg hA (Real.exp_pos _).le
  obtain ⟨_,hac,hd⟩ := hu T ht
  change AbsolutelyContinuousOnInterval q 0 T at hac
  change ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt q (e t) t at hd
  have hI : Ioc s T ⊆ Ici 0 := fun _ h => hs.trans h.1.le
  have hsub : uIcc s T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT,uIcc_of_le ht.le]; exact Icc_subset_Icc_left hs
  have hder : ∀ᵐ t ∂volume.restrict (Ioc s T), HasDerivAt (fun t => sign • q t) (sign • e t) t :=
    by
      filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left (b := T) hs) (le_refl volume)) hd] with t hx
      exact hx.const_smul sign
  have hderS := hder.mono (fun t h => S.hasFDerivAt.comp_hasDerivAt t h)
  have he := (unaveraged_positive_energy hT
    (S.lipschitzWith.comp_absolutelyContinuousOnInterval ((hac.mono hsub).const_smul sign)) hderS (S (R H.val)) hm).2
  have hp := poloidal_diffusion_time_pair geo ha hL hv B J
  have hsign : ∀ᵐ t ∂volume.restrict (Ioc s T),
      inner ℝ (Lp.posPart (S (sign • q t)-m t • S (R H.val))) (S (sign • e t)-deriv m t • S (R H.val)) ≤ 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono hI (le_refl volume)) sol.graph,
      ae_mono (Measure.restrict_mono hI (le_refl volume)) hp,
      hdiff,ae_restrict_mem measurableSet_Ioc] with t hg hpower hdif hmem
    have htime := hI hmem
    obtain ⟨d,hd0,hd'⟩ := hdif
    let y := sign • (u t).val-m t • H.val
    let p := positivePoloidalJet y
    obtain ⟨htest,hcur⟩ := poloidal_barrier_current geo hg
      (solution_preserves_initial_symmetry geo ha hM hL hv sol hsym htime) (hcurl t htime) H sign (m t)
    have hpos : Lp.posPart (sign • q t - m t • R H.val) = R p := by
      change _ = poloidalRestriction geo (positivePoloidalJet y)
      rw [poloidalRestriction_posPart]; simp [y,q,R]
    have htestS : Lp.posPart (S (sign • q t)-m t • S (R H.val)) = S (R p) := by
      calc
        _ = Lp.posPart (S (sign • q t-m t • R H.val)) := by simp only [map_sub,map_smul]
        _ = _ := (w.posPart _).trans (congrArg S hpos)
    have hpair := w.inner_le (q := sign • q t-m t • R H.val) (conductor_transmission_barrier_nonneg geo hk hc hrep)
    rw [hpos] at hpair
    rw [htestS,map_smul,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hm']
    change sign*inner ℝ (S (R p)) (S (poloidalTimeSource geo v B J t)) - _ ≤ _
    rw [hpower w d hd' (R p)]
    obtain ⟨hform,hbar⟩ := hsp p htest
    have hpp : 0 ≤ poloidalJetPair p p := Finset.sum_nonneg (fun i _ => real_inner_self_nonneg)
    change 2*Real.pi*(poloidalJetPair p p+m t*poloidalJetPair H.val p) = sign*inner ℝ (J t) _ at hcur
    have hdp : 0 ≤ d*(2*Real.pi)*poloidalJetPair p p := mul_nonneg (mul_nonneg (ha.le.trans hd0) (by positivity)) hpp
    have hdiff' := mul_le_mul_of_nonneg_right hd0 (mul_nonneg (by positivity : 0 ≤ 2*Real.pi) hform)
    change rate*inner ℝ (R H.val) (R p) ≤ _ at hbar
    change inner ℝ (S (R p)) (S (R H.val)) ≤ inner ℝ (R p) (R H.val) at hpair
    rw [←real_inner_comm (R p) (R H.val)] at hpair
    have hcompare := mul_le_mul_of_nonneg_left hpair (mul_nonneg hr.le (hm0 t))
    nlinarith only [congrArg (d*·) hcur,hdp,hcompare,mul_le_mul_of_nonneg_left
      (show rate*inner ℝ (R H.val) (R p) ≤ d*(2*Real.pi)*poloidalJetPair H.val p by linarith only [hbar,hdiff',mul_assoc a (2*Real.pi) (poloidalJetPair H.val p),mul_assoc d (2*Real.pi) (poloidalJetPair H.val p)]) (hm0 t)]
  have hn := integral_nonpos_of_ae hsign
  simp only [Function.comp_apply] at he
  rw [←he] at hn
  simpa [q,m,S] using sub_nonpos.mp hn

/-- Zero positive energy in the conductor is equivalent to an almost-everywhere
upper bound for the physical scalar potential there. -/
theorem conductor_positive_energy_zero {G : Set (E 3)} (geo : Geometry G) (y : PoloidalJet) :
    positiveEnergy (poloidalRestriction geo y) = 0 ↔
      ∀ᵐ x ∂volume.restrict G, poloidalValue y (radiusHeight x) ≤ 0 := by
  let q := poloidalRestriction geo y
  have h0 : positiveEnergy q = 0 ↔ Lp.posPart q = 0 := by simp [positiveEnergy]
  rw [show positiveEnergy (poloidalRestriction geo y) = positiveEnergy q from rfl,h0]
  have hsign : Lp.posPart q = 0 ↔ ∀ᵐ p ∂conductorPivotMeasure G, q p ≤ 0 := by
    constructor
    · intro h
      have hp := Lp.coeFn_posPart q
      rw [h] at hp
      filter_upwards [hp,Lp.coeFn_zero ℝ 2 (conductorPivotMeasure G)] with p hx hz
      change _ = max (q p) 0 at hx
      rw [hz] at hx
      exact (le_max_left _ _).trans hx.symm.le
    · intro h; apply Lp.ext
      filter_upwards [Lp.coeFn_posPart q,Lp.coeFn_zero ℝ 2 (conductorPivotMeasure G),h] with p hx hz hp
      rw [hx,hz,max_eq_right hp]; rfl
  rw [hsign]
  change (∀ᵐ p ∂(conductorDensity G).map squareCoordinates, q p ≤ 0) ↔ _
  rw [ae_map_iff squareCoordinates_continuous.measurable.aemeasurable (measurableSet_le (Lp.stronglyMeasurable q).measurable measurable_const),
    conductorDensity_ae]
  apply eventually_congr
  filter_upwards [poloidalRestriction_ae geo y,ae_restrict_of_ae (s := G) (poloidalCoefficient_ae y),
    ae_restrict_of_ae (s := G) (radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet))] with x hx hy hp
  have hr := Real.sqrt_pos.mpr (show 0 < (radiusHeight x).1 from hp)
  change poloidalRestriction geo y (squareCoordinates x) ≤ 0 ↔ _; rw [hx,hy]
  change _ / _ ≤ 0 ↔ Real.sqrt (radiusHeight x).1 * _ ≤ 0
  rw [div_le_iff₀ hr,zero_mul,← mul_zero (Real.sqrt (radiusHeight x).1),mul_le_mul_iff_right₀ hr,mul_zero]

/-- For arbitrary admissible coefficients, ordering throughout a conductor
time interval implies ordering in every vacuum component at every time of
that interval. Magnetic continuity also covers times with no L² current. -/
theorem poloidal_order_in_vacuum {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {c : Coefficients} (hc : Admissible G c a M L)
    {B J} (sol : Solution G c B J) (hsym : Axisymmetric (B 0)) {u : ℝ → poloidalEnergySpace}
    (hu : ContinuousOn u (Ici 0)) (hcurl : ∀ t ≥ 0, cylindricalCurl (u t) = meridionalProjection (B t))
    (H : poloidalEnergySpace) (hH : ∀ p ∈ positivePoloidalTests, 0 ≤ poloidalJetPair H.val p)
    (sign : ℝ) {s T : ℝ} (hs : 0 ≤ s) (hT : s < T) {m : ℝ → ℝ}
    (hm : ContinuousOn m (Icc s T)) (hm₀ : ∀ t ∈ Icc s T, 0 ≤ m t)
    (horder : ∀ᵐ t ∂volume.restrict (Icc s T), positiveEnergy
      (poloidalRestriction geo (sign • (u t).val - m t • H.val)) = 0) :
    ∀ t ∈ Icc s T, ∀ᵐ y ∂volume.restrict meridianHalf,
      sign*poloidalValue (u t).val y ≤ m t*poloidalValue H.val y := by
  let z t := sign • (u t).val-m t • H.val
  let q t := Lp.posPart (z t 2)
  have hI : Icc s T ⊆ Ici 0 := fun _ h => hs.trans h.1
  have hcon : ContinuousOn q (Icc s T) := by
    have hz : ContinuousOn z (Icc s T) := ((continuous_subtype_val.comp_continuousOn (hu.mono hI)).const_smul sign).sub
      (hm.smul continuousOn_const)
    exact (Lp.lipschitzWith_pos_part.lipschitzWith_compLp (max_eq_right le_rfl)).continuous.comp_continuousOn
      ((continuous_apply (2 : Fin 3)).comp_continuousOn hz)
  have hzero : q =ᵐ[volume.restrict (Icc s T)] fun _ => 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono hI (le_refl volume)) sol.graph,horder,ae_restrict_mem measurableSet_Icc]
      with t hg ht hm'
    let p := positivePoloidalJet (z t)
    have hloc : poloidalRestriction geo p = 0 := by
      rw [show poloidalRestriction geo p = Lp.posPart (poloidalRestriction geo (z t)) from poloidalRestriction_posPart ..]
      simpa [positiveEnergy,z] using ht
    obtain ⟨hp,h⟩ := poloidal_barrier_current geo hg (solution_preserves_initial_symmetry geo ha hM hL hc sol hsym (hI hm'))
      (hcurl t (hI hm')) H sign (m t)
    change 2*Real.pi*(poloidalJetPair p p+m t*poloidalJetPair H.val p) = sign*inner ℝ (J t) (conductorProbeLift _ (poloidalRestriction geo p)) at h
    rw [hloc,map_zero,inner_zero_right,mul_zero,mul_eq_zero] at h
    have hsum := h.resolve_left (by positivity)
    have hz' : poloidalJetPair p p ≤ 0 := by linarith only [hsum,mul_nonneg (hm₀ t hm') (hH p hp)]
    have hone : inner ℝ (p 2) (p 2) ≤ poloidalJetPair p p :=
      Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => real_inner_self_nonneg (x := p i)) (Finset.mem_univ 2)
    have hz2 := inner_self_eq_zero.mp (le_antisymm (hone.trans hz') real_inner_self_nonneg)
    exact (positivePoloidalJet_angular (z t)).symm.trans hz2
  have hpoint := Measure.eqOn_Icc_of_ae_eq volume hT.ne hzero hcon continuousOn_const
  intro t ht
  have hq := Lp.coeFn_posPart (z t 2)
  change Lp.posPart (z t 2) =ᵐ[_] _ at hq
  rw [show Lp.posPart (z t 2) = 0 from hpoint ht] at hq
  filter_upwards [hq,Lp.coeFn_zero ℝ 2 (volume.restrict meridianHalf),
    Lp.coeFn_sub (sign • (u t).val 2) (m t • H.val 2),Lp.coeFn_smul sign ((u t).val 2),Lp.coeFn_smul (m t) (H.val 2)] with y hq hz hsub h₁ h₂
  have hval : z t 2 y ≤ 0 := (le_max_left ..).trans (hq.symm.le.trans hz.le)
  change (sign • (u t).val 2 - m t • H.val 2) y ≤ 0 at hval
  rw [hsub,Pi.sub_apply,h₁,h₂,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hval
  dsimp [poloidalValue]
  nlinarith only [mul_le_mul_of_nonneg_left (sub_nonpos.mp hval) (Real.sqrt_nonneg y.1)]

/-- Each bounded time interval admits a finite subdivision. Within each
subinterval diffusivity can vary by any measurable time factor multiplying a
fixed spatial profile. The profile may change at the subdivision points. -/
def PiecewiseSeparablePoloidalDiffusion (G : Set (E 3)) (v : Coefficients) (a : ℝ) : Prop :=
  ∀ s T : ℝ, 0 ≤ s → s ≤ T → Relation.ReflTransGen
    (fun l r => l ≤ r ∧ ∃ w : PoloidalDiffusionScale, w.MatchesOn G v a l r) s T

theorem piecewiseSeparable_of_profile {G : Set (E 3)} {v : Coefficients} {a : ℝ} (w : PoloidalDiffusionScale)
    (h : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∃ d ≥ a, ∀ᵐ x ∂volume.restrict G,
      v.eta (t,x)*(w.value (squareCoordinates x))^2 = d ∧ v.a (t,x) = 0 ∧ v.vz (t,x) = 0) :
    PiecewiseSeparablePoloidalDiffusion G v a :=
  fun s T hs hT => Relation.ReflTransGen.single ⟨hT,w,ae_mono (Measure.restrict_mono
    (show Ioc s T ⊆ Ici 0 from fun _ hx => hs.trans hx.1.le) (le_refl volume)) h⟩

theorem piecewiseSeparable_of_uniform {G : Set (E 3)} {v : Coefficients} {a : ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∃ d ≥ a, ∀ᵐ x ∂volume.restrict G,
      v.eta (t,x) = d ∧ v.a (t,x) = 0 ∧ v.vz (t,x) = 0) : PiecewiseSeparablePoloidalDiffusion G v a := by
  let w : PoloidalDiffusionScale := ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_lt_one,le_rfl⟩⟩
  apply piecewiseSeparable_of_profile w
  simpa [w] using h

/-- A local comparison can be restarted at consecutive profile changes. Once
it holds in the conductor, the global Ampère identity gives the ordering in
the vacuum, including each cavity, at every time. -/
theorem poloidal_comparison_on_subintervals {G : Set (E 3)} (geo : Geometry G) {a M L : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) {v : Coefficients} (hv : Admissible G v a M L)
    {B J} (sol : Solution G v B J) (hrot : Axisymmetric (B 0)) {u : ℝ → poloidalEnergySpace}
    (huc : ContinuousOn u (Ici 0)) (hcurl : ∀ t ≥ 0, cylindricalCurl (u t) = meridionalProjection (B t))
    (H : poloidalEnergySpace) {k c rate : ℝ} (hrep : RepresentsPoloidalJet (fun y => transmissionBarrier k c y.1 y.2) H.val)
    (hform : ∀ p ∈ positivePoloidalTests, 0 ≤ poloidalJetPair H.val p)
    (step : ℝ → ℝ → Prop)
    (cover : ∀ s t : ℝ, 0 ≤ s → s ≤ t → Relation.ReflTransGen (fun l r => l ≤ r ∧ step l r) s t)
    (localOrder : ∀ l r sign A : ℝ, 0 ≤ l → l ≤ r → 0 ≤ A → step l r →
      let R := poloidalRestriction geo
      positiveEnergy (sign • R (u l).val-A • R H.val) = 0 →
      positiveEnergy (sign • R (u r).val-(A*Real.exp (-rate*(r-l))) • R H.val) = 0) :
    ∀ s sign A : ℝ, 0 ≤ s → 0 ≤ A →
      (∀ᵐ x ∂volume.restrict G, sign*poloidalValue (u s).val (radiusHeight x) ≤ A*transmissionBarrier k c (radiusHeight x).1 (radiusHeight x).2) →
      ∀ t ≥ s, ∀ᵐ y ∂volume.restrict meridianHalf,
        sign*poloidalValue (u t).val y ≤ A*Real.exp (-rate*(t-s))*transmissionBarrier k c y.1 y.2 := by
  intro s sign A hs hA hinit t ht
  have hval : poloidalValue H.val =ᵐ[volume.restrict meridianHalf] fun y => transmissionBarrier k c y.1 y.2 := by
    filter_upwards [hrep 2,ae_restrict_mem isOpen_meridianHalf.measurableSet] with y hy hh
    change H.val 2 y = _ / Real.sqrt y.1 at hy
    rw [poloidalValue,hy]; field_simp [(Real.sqrt_pos.mpr (show 0 < y.1 from hh)).ne']
  let R := poloidalRestriction geo
  have hstart : positiveEnergy (sign • R (u s).val-A • R H.val) = 0 := by
    rw [←map_smul,←map_smul,←map_sub,conductor_positive_energy_zero]
    filter_upwards [hinit,ae_restrict_of_ae (s := G) (radiusHeight_quasi.ae hval),
      ae_restrict_of_ae (s := G) (radiusHeight_quasi.ae (Lp.coeFn_sub (sign • (u s).val 2) (A • H.val 2))),
      ae_restrict_of_ae (s := G) (radiusHeight_quasi.ae (Lp.coeFn_smul sign ((u s).val 2))),
      ae_restrict_of_ae (s := G) (radiusHeight_quasi.ae (Lp.coeFn_smul A (H.val 2)))] with x hi hh hsub h₁ h₂
    change Real.sqrt (radiusHeight x).1*((sign • (u s).val 2-A • H.val 2) (radiusHeight x)) ≤ 0
    rw [hsub,Pi.sub_apply,h₁,h₂,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    rw [←hh] at hi; dsimp [poloidalValue] at hi; nlinarith only [hi]
  let m := fun z => A*Real.exp (-rate*(z-s))
  have hor z (hz : z ∈ Icc s (t+1)) : positiveEnergy (R (sign • (u z).val-m z • H.val)) = 0 := by
    have hchain := cover s z hs hz.1
    have order : s ≤ z ∧ positiveEnergy (sign • R (u z).val-m z • R H.val) = 0 := by
      clear hz
      induction hchain with
      | refl => exact ⟨le_rfl,by simpa only [m,sub_self,mul_zero,Real.exp_zero,mul_one] using hstart⟩
      | @tail l r _ hstep ih =>
        obtain ⟨hlr,hw⟩ := hstep
        have he := localOrder l r sign (m l) (hs.trans ih.1) hlr (mul_nonneg hA (Real.exp_pos _).le) hw ih.2
        have hscale : m l * Real.exp (-rate*(r-l)) = m r := by
          dsimp [m]; rw [mul_assoc,←Real.exp_add]; congr 2; ring
        rw [hscale] at he
        exact ⟨ih.1.trans hlr,he⟩
    simpa only [map_sub,map_smul] using order.2
  have he := poloidal_order_in_vacuum geo ha hM hL hv sol hrot huc hcurl H hform sign hs
    (show s < t+1 by linarith) (m := m) (by dsimp [m]; fun_prop)
    (fun z _ => mul_nonneg hA (Real.exp_pos _).le)
    ((ae_restrict_mem measurableSet_Icc).mono hor) t ⟨ht,by linarith⟩
  filter_upwards [he,hval] with y hy hh
  rw [←hh]; exact hy

/-- For piecewise separable diffusivity and vanishing meridional flow,
ordering in the conductor at the starting time implies the exponentially
decaying barrier in the conductor, the exterior and all cavities at every
later time. Each interval uses its own spatial multiplier. At a switching
time the physical ordering supplies the initial value for the next interval. -/
theorem diffusion_barrier_all_times {G : Set (E 3)} (geo : Geometry G) {a : ℝ} (ha : 0 < a) :
    ∃ k c rate : ℝ, 0 < k ∧ 0 < c ∧ 0 < rate ∧
      ∀ {M L : ℝ} {v : Coefficients}, a ≤ M → 0 ≤ L → Admissible G v a M L →
      PiecewiseSeparablePoloidalDiffusion G v a →
      ∀ {B J}, Solution G v B J → Axisymmetric (B 0) →
      ∃ u : ℝ → poloidalEnergySpace, (∀ t ≥ 0, cylindricalCurl (u t) = meridionalProjection (B t)) ∧
        ∀ (s sign A : ℝ), 0 ≤ s → 0 ≤ A →
        (∀ᵐ x ∂volume.restrict G, sign*poloidalValue (u s).val (radiusHeight x) ≤
          A*transmissionBarrier k c (radiusHeight x).1 (radiusHeight x).2) →
        ∀ t ≥ s, ∀ᵐ y ∂volume.restrict meridianHalf,
          sign*poloidalValue (u t).val y ≤ A*Real.exp (-rate*(t-s))*transmissionBarrier k c y.1 y.2 := by
  obtain ⟨k,c,rate,H,hk,hc,hr,hrep,hform,h⟩ := solution_diffusion_poloidal_barrier geo ha
  refine ⟨k,c,rate,hk,hc,hr,?_⟩
  intro M L v hM hL hv hf B J sol hrot
  obtain ⟨u,huc,hcurl,htime⟩ := h hM hL hv sol hrot
  refine ⟨u,hcurl,?_⟩
  apply poloidal_comparison_on_subintervals geo ha hM hL hv sol hrot huc hcurl H hrep hform
    (fun l r => ∃ w : PoloidalDiffusionScale, w.MatchesOn G v a l r) hf
  intro l r sign A hl hlr hA step
  dsimp only
  intro hinit
  obtain ⟨w,hw⟩ := step
  have he := htime l r sign A w hl hlr hA hw
  change positiveEnergy _ ≤ positiveEnergy _ at he
  rw [(w.energy_zero _).mpr hinit] at he
  exact (w.energy_zero _).mp (le_antisymm he (by unfold positiveEnergy; positivity))

end Cowling.Weak
