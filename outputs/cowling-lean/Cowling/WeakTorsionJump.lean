module
public import Cowling.WeakTemporalTorsion
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff
namespace Cowling.Weak

/-- A nonnegative smooth toroidal field supported inside the conductor has
strictly positive bulk load and zero cavity moments. Thus the normalized
prescribed-flux problem has a nonzero load even in a conductor without cavities. -/
theorem unit_toroidal_load_nonzero {G : Set (E 3)} (geo : Geometry G) : ¬ UnitToroidalTorsion geo 0 := by
  obtain ⟨x,hx⟩ := geo.connected.nonempty
  let p := squareCoordinates x
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (openMeridianConductor_isOpen geo.isOpen) p ((squareCoordinates_mem_conductor geo x).mpr hx)
  let β : ContDiffBump p := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let φ := physicalProfileTest β.contDiff β.hasCompactSupport
  have hvan (y) (hy : y ∉ G) : φ y = 0 := by
    change β (squareCoordinates y) = 0
    apply notMem_support.mp
    rw [β.support_eq]
    exact fun hh => hy ((squareCoordinates_mem_conductor geo y).mp (hball hh))
  have hrot (θ y) : φ (rotate θ y) = φ y := by
    have hρ : rhoSquared3 (rotate θ y) = rhoSquared3 y := by
      simpa [rhoSquared3,horizontalMoment,pow_two] using (rotate_moments θ y y).1
    change β (rhoSquared3 (rotate θ y),y 2) = β (rhoSquared3 y,y 2)
    rw [hρ]
  have hder y : y 0*partialTest 1 φ y = y 1*partialTest 0 φ y := by
    have h := meridianLift_partial ((show ContDiff ℝ ∞ (β : ℝ × ℝ → ℝ) from β.contDiff).differentiable (by simp)) y
    change y 0*spatialPartial 1 (meridianLift β) y = y 1*spatialPartial 0 (meridianLift β) y
    rw [h.1,h.2.1]; ring
  let b := testField (azimuthalTest φ)
  let j := azimuthalCurlField φ
  have htr : ToroidalTraces G (fun _ : Fin 0 => ∅) (fun _ => 0) φ :=
    ⟨Fin.elim0,fun i => Fin.elim0 i,Fin.elim0,Fin.elim0,fun D hD _ y hy =>
      hvan y (fun hG => Set.disjoint_left.mp (vacuumComponent_open_disjoint hD).2 hG hy)⟩
  have hg : CurlGraph G b j := toroidal_test_graph geo htr hder
  have hval : b =ᵐ[volume] (fun y => φ y • rotationGenerator y) :=
    (testField_eq_ae (azimuthalTest φ)).mono (fun y hy => hy.trans (azimuthalTest_eq_generator φ y))
  have ht : azimuthalProjection b = b := by
    apply Lp.ext
    filter_upwards [azimuthalProjection_ae b,hval] with y hy he
    rw [hy,he,generator_azimuthal_fixed]
  have hcap D (hD : D ∈ toroidalCavities geo) : normalizedCavityMoment D b = 0 := by
    have hcomp := (mem_toroidalCavities geo).mp hD
    have hzero : CarriesMode D b 0 := by
      filter_upwards [ae_restrict_mem (vacuumComponent_open_disjoint hcomp.1).1.measurableSet,ae_restrict_of_ae hval] with y hy he
      rw [he,hvan y (fun hG => Set.disjoint_left.mp (vacuumComponent_open_disjoint hcomp.1).2 hG hy),zero_smul,zero_smul]
    exact normalizedCavityMoment_of_component (cavity_mode_memLp geo hcomp.1 hcomp.2.1 hcomp.2.2).2 (component_of_mode hzero)
  have hcoef : (∫ y in G, angularCoefficient y (b y)) = ∫ y, φ y := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := G) hval,ae_restrict_of_ae (s := G)
      (radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet))] with y hv hpos
    have hn := (Real.sqrt_pos.mp (show 0 < Real.sqrt (rhoSquared3 y) from hpos)).ne'
    rw [hv]
    change (y 0*(φ y*y 0)-y 1*(φ y*(-y 1)))/rhoSquared3 y = φ y
    apply (div_eq_iff hn).mpr
    unfold rhoSquared3; ring
  have hpos : 0 < ∫ y, φ y := φ.contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    φ.hasCompactSupport (fun _ => β.nonneg) (x := x) (by
      change β p ≠ 0
      rw [β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)]; norm_num)
  intro hz
  have h := hz b j hg (invariant_azimuthalTest_symmetry φ hrot) ht
  rw [hcoef,Finset.sum_eq_zero (fun D hD => by rw [hcap D hD,mul_zero]),add_zero,inner_zero_right] at h
  linarith

/-- An admissible diffusivity can double instantaneously. Its spatial weak
gradient vanishes for all times, including the switching time. -/
def switchingDiffusivity (t : ℝ) : ℝ := if t < 1 then 1 else 2

def scalarDiffusivityCoefficients (d : ℝ → ℝ) : Coefficients := ⟨fun p => d p.1,0,0,0⟩

def switchingCoefficients : Coefficients := scalarDiffusivityCoefficients switchingDiffusivity

theorem scalarDiffusivity_admissible (G : Set (E 3)) {d : ℝ → ℝ} (hme : Measurable d)
    (hbound : ∀ t, d t ∈ Icc 1 2) : Admissible G (scalarDiffusivityCoefficients d) 1 2 0 := by
  have hm (f : ℝ → ℝ) (hf : Measurable f) : MeasurableAxisScalar G (fun p => f p.1) :=
    ⟨(hf.comp measurable_fst).aestronglyMeasurable,ae_of_all _ (fun _ _ => ae_of_all _ (fun _ => rfl))⟩
  have hg (f : ℝ → ℝ) : SpatialGradientBound G (fun p => f p.1) 0 := by
    apply ae_of_all; intro t
    refine ⟨0,aestronglyMeasurable_const,by simp,?_⟩
    intro φ hφ i
    have hder : (∫ x in G, spatialPartial i φ x) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := spatialPartial i (φ : E 3 → ℝ)) (fun x hx => image_eq_zero_of_notMem_tsupport
        (fun hh => hx (hφ (tsupport_fderiv_apply_subset ℝ (cartesianBasis i) hh))))]
      have hi : Integrable (partialTest i φ : E 3 → ℝ) := (partialTest i φ).contDiff.continuous.integrable_of_hasCompactSupport
        (partialTest i φ).hasCompactSupport
      change Integrable (fun x => fderiv ℝ (φ : E 3 → ℝ) x (cartesianBasis i)) volume at hi
      have hiφ : Integrable (φ : E 3 → ℝ) := φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (𝕜 := ℝ)
        (f := fun _ : E 3 => (1:ℝ)) (g := (φ : E 3 → ℝ)) (v := cartesianBasis i)
        (by simp) (by simpa only [one_mul] using hi) (by simpa using hiφ)
        (fun _ _ => differentiableAt_const _) (fun x _ => φ.contDiff.differentiable (by simp) x)
      simpa [spatialPartial] using h
    simp [integral_const_mul,hder]
  refine ⟨hm _ hme,hm (fun _ => 0) measurable_const,hm (fun _ => 0) measurable_const,hm (fun _ => 0) measurable_const,hg d,hg (fun _ => 0),?_⟩
  apply ae_of_all; intro t; apply ae_of_all; intro x
  simpa [scalarDiffusivityCoefficients] using hbound t

theorem switching_admissible (G : Set (E 3)) : Admissible G switchingCoefficients 1 2 0 :=
  scalarDiffusivity_admissible G (measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const)
    (fun t => by by_cases h : t < 1 <;> simp [switchingDiffusivity,h])

/-- For a spatially constant diffusivity, the equation that prescribes the
bulk load and each cavity flux uniquely prescribes the scaled physical field.
The common field is nonzero on every allowed geometry. -/
theorem scalar_torsion_field {G : Set (E 3)} (geo : Geometry G) :
    ∃ w : Field, w ≠ 0 ∧ ∀ {b j : Field} {s : ℝ}, CurlGraph G b j → Axisymmetric b →
      azimuthalProjection b = b → UnitToroidalTorsion geo (s • j) → s • b = w := by
  obtain ⟨w,k,hw,hr,ht,hk,_,_⟩ := geometry_nonnegative_variational_torsion geo
  obtain ⟨P,hP⟩ := geometry_toroidal_current_recovery geo
  have hwn : w ≠ 0 := by
    intro hz
    rw [hz] at hw
    have hj := curlGraph_current_unique hw ((curlGraphSubmodule G).zero_mem : CurlGraph G 0 0)
    change k = 0 at hj
    exact unit_toroidal_load_nonzero geo (hj ▸ hk)
  refine ⟨w,hwn,?_⟩
  intro b j s hg hrot hproj hu
  have hsg : CurlGraph G (s • b) (s • j) := (curlGraphSubmodule G).smul_mem s (x := (b,j)) hg
  have hsa := axisymmetricSubmodule.smul_mem s hrot
  have hsp : azimuthalProjection (s • b) = s • b := by rw [map_smul,hproj]
  let I := ContinuousLinearMap.id ℝ Field
  have h := torsion_current_stability geo (A := I) (D := I) (a := 1)
    (fun v => by simp [I,pow_two]) hsg hsa hsp hw hr ht hu hk
  have hj : s • j = k := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [I] using h))
  exact (hP hsg hsa hsp).symm.trans ((congrArg P hj).trans (hP hw hr ht))

/-- On every allowed geometry, the normalized instantaneous correctors for the
switching coefficient have no continuous field representative on the interval.
This obstruction applies even when the variational equation is imposed only
at almost every time. -/
theorem switching_torsion_not_continuous {G : Set (E 3)} (geo : Geometry G) :
    ¬ ∃ b j : ℝ → Field, ContinuousOn b (Icc 0 2) ∧ ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 2),
      CurlGraph G (b t) (j t) ∧ Axisymmetric (b t) ∧ azimuthalProjection (b t) = b t ∧
        UnitToroidalTorsion geo (switchingDiffusivity t • j t) := by
  rintro ⟨b,j,hc,he⟩
  obtain ⟨w,hwn,hscale⟩ := scalar_torsion_field geo
  have hscalar := he.mono (fun t hh => hscale hh.1 hh.2.1 hh.2.2.1 hh.2.2.2)
  have h₁ : EqOn b (fun _ => w) (Icc 0 1) := by
    apply Measure.eqOn_Icc_of_ae_eq (μ := volume) (by norm_num)
      _ (hc.mono (Icc_subset_Icc_right (by norm_num))) continuousOn_const
    rw [←restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_mono (Measure.restrict_mono (show Ioo (0:ℝ) 1 ⊆ Icc 0 2 by intro t ht; exact ⟨ht.1.le,ht.2.le.trans (by norm_num)⟩) (le_refl volume)) hscalar,
      ae_restrict_mem measurableSet_Ioo] with t h ht
    simpa [switchingDiffusivity,ht.2] using h
  have h₂ : EqOn (fun t => (2:ℝ) • b t) (fun _ => w) (Icc 1 2) := by
    have hI : Icc (1:ℝ) 2 ⊆ Icc 0 2 := Icc_subset_Icc_left (by norm_num)
    apply Measure.eqOn_Icc_of_ae_eq (μ := volume) (by norm_num) _ ((hc.mono hI).const_smul (2:ℝ)) continuousOn_const
    filter_upwards [ae_mono (Measure.restrict_mono hI (le_refl volume)) hscalar,ae_restrict_mem measurableSet_Icc]
      with t h ht
    simpa [switchingDiffusivity,not_lt.mpr ht.1] using h
  have hleft : b 1 = w := h₁ (by norm_num)
  have hright : (2:ℝ) • b 1 = w := h₂ (by norm_num)
  rw [hleft,two_smul] at hright
  exact hwn (add_eq_left.mp hright)

/-- The diffusivity takes the value 2 on alternating open intervals to the
right of time 1. The intervals and the gaps between them accumulate at 1. -/
def oscillatingDiffusivity (t : ℝ) : ℝ := by
  classical
  exact if t ∈ ⋃ n : ℕ, Ioo (1+(1/4:ℝ)^n/2) (1+(1/4:ℝ)^n) then 2 else 1

theorem oscillating_admissible (G : Set (E 3)) :
    Admissible G (scalarDiffusivityCoefficients oscillatingDiffusivity) 1 2 0 := by
  classical
  apply scalarDiffusivity_admissible G
  · exact measurable_const.ite (MeasurableSet.iUnion (fun _ => measurableSet_Ioo)) measurable_const
  · intro t; unfold oscillatingDiffusivity; split <;> norm_num

/-- Uniform admissibility of the coefficients permits infinite total variation
of the normalized weights on a finite interval. This holds for every
representative satisfying the spatial equation almost everywhere in time. -/
theorem oscillating_torsion_not_boundedVariation {G : Set (E 3)} (geo : Geometry G) :
    ¬ ∃ b j : ℝ → Field, BoundedVariationOn b (Icc 0 2) ∧ ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 2),
      CurlGraph G (b t) (j t) ∧ Axisymmetric (b t) ∧ azimuthalProjection (b t) = b t ∧
        UnitToroidalTorsion geo (oscillatingDiffusivity t • j t) := by
  classical
  rintro ⟨b,j,hbv,he⟩
  obtain ⟨w,hwn,hscale⟩ := scalar_torsion_field geo
  have hval := he.mono (fun t h => hscale h.1 h.2.1 h.2.2.1 h.2.2.2)
  obtain ⟨v,hlim⟩ := hbv.exists_tendsto_right 1
  let r (n : ℕ) := (1/4:ℝ)^n
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  have h1 (n) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hrange {l u : ℝ} (hl : 1 ≤ l) (hu : u ≤ 2) (hlt : l < u) :
      ∃ t ∈ Ioo l u, oscillatingDiffusivity t • b t = w := by
    have hsub : Ioo l u ⊆ Icc (0:ℝ) 2 := fun _ h => ⟨zero_le_one.trans (hl.trans h.1.le),h.2.le.trans hu⟩
    let : NeZero (volume.restrict (Ioo l u)) := ⟨fun hz =>
      (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hlt)).ne' (Measure.restrict_eq_zero.mp hz)⟩
    exact ((ae_restrict_mem measurableSet_Ioo).and (ae_mono (Measure.restrict_mono hsub (le_refl volume)) hval)).exists
  have hhi (n) := hrange (l := 1+r n/2) (u := 1+r n)
    (by linarith [hr n]) (by linarith [h1 n]) (by linarith [hr n])
  have hlo (n) := hrange (l := 1+r n/4) (u := 1+r n/2)
    (by linarith [hr n]) (by linarith [h1 n]) (by linarith [hr n])
  choose t ht htval using hhi
  choose s hs hsval using hlo
  have hseq (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Ioo 1 (1+r n)) :
      Tendsto f atTop (𝓝[Icc (0:ℝ) 2 ∩ Ioi 1] 1) := by
    have hz : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add hz)
      (fun n => (hf n).1.le) (fun n => (hf n).2.le),?_⟩
    exact .of_forall (fun n => ⟨⟨zero_le_one.trans (hf n).1.le,by linarith [(hf n).2,h1 n]⟩,(hf n).1⟩)
  have htv : Tendsto (fun n => b (t n)) atTop (𝓝 v) :=
    hlim.comp (hseq t (fun n => ⟨by linarith [(ht n).1,hr n],(ht n).2⟩))
  have hsv : Tendsto (fun n => b (s n)) atTop (𝓝 v) :=
    hlim.comp (hseq s (fun n => ⟨by linarith [(hs n).1,hr n],by linarith [(hs n).2,hr n]⟩))
  have htwo (n) : (2:ℝ) • b (t n) = w := by
    have h : t n ∈ ⋃ k : ℕ, Ioo (1+r k/2) (1+r k) := mem_iUnion.mpr ⟨n,ht n⟩
    simpa only [oscillatingDiffusivity,ite_eq_left (show t n ∈ ⋃ k : ℕ, Ioo (1+(1/4:ℝ)^k/2) (1+(1/4:ℝ)^k) from h)] using htval n
  have hone (n) : b (s n) = w := by
    have h : s n ∉ ⋃ k : ℕ, Ioo (1+r k/2) (1+r k) := by
      intro hmem
      obtain ⟨k,hk⟩ := mem_iUnion.mp hmem
      rcases le_or_gt k n with hn|hn
      · have hnk : r n ≤ r k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        linarith [(hs n).2,hk.1]
      · have hnk : r k ≤ r (n+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        have hh : r (n+1) = r n/4 := by dsimp [r]; rw [pow_succ]; ring
        linarith [(hs n).1,hk.2]
    simpa only [oscillatingDiffusivity,ite_eq_right (show s n ∉ ⋃ k : ℕ, Ioo (1+(1/4:ℝ)^k/2) (1+(1/4:ℝ)^k) from h),one_smul] using hsval n
  have h₁ : v = w := tendsto_nhds_unique hsv ((tendsto_const_nhds (x := w)).congr (fun n => (hone n).symm))
  have h₂ : (2:ℝ) • v = w := tendsto_nhds_unique (htv.const_smul (2:ℝ))
    ((tendsto_const_nhds (x := w)).congr (fun n => (htwo n).symm))
  rw [h₁,two_smul] at h₂
  exact hwn (add_eq_left.mp h₂)

end Cowling.Weak
