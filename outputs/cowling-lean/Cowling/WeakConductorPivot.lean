module

public import Cowling.WeakVacuumCirculation
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-! The square-radius conductor measure includes both the physical volume and
the squared length of the azimuthal generator. Its L² space represents arbitrary
conductor probe coefficients, including the positive part of a potential. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ENNReal Topology ContDiff

namespace Cowling.Weak

def squareCoordinates (x : E 3) : ℝ × ℝ := (rhoSquared3 x,x 2)

theorem squareCoordinates_continuous : Continuous squareCoordinates := by unfold squareCoordinates rhoSquared3; fun_prop

def rotationGenerator (x : E 3) : E 3 := !₂[-x 1,x 0,0]

theorem rotationGenerator_norm_sq (x : E 3) : ‖rotationGenerator x‖^2 = rhoSquared3 x := by
  rw [norm3_sq]; simp [rotationGenerator,rhoSquared3,add_comm]

def conductorDensity (G : Set (E 3)) : Measure (E 3) :=
  (volume.restrict G).withDensity (fun x => ENNReal.ofReal (rhoSquared3 x))

def conductorPivotMeasure (G : Set (E 3)) : Measure (ℝ × ℝ) := (conductorDensity G).map squareCoordinates

abbrev ConductorPivot (G : Set (E 3)) := Lp ℝ 2 (conductorPivotMeasure G)

theorem conductor_measure_preserving (G : Set (E 3)) :
    MeasurePreserving squareCoordinates (conductorDensity G) (conductorPivotMeasure G) :=
  ⟨squareCoordinates_continuous.measurable,rfl⟩

theorem rhoSquared3_measurable : Measurable rhoSquared3 := by unfold rhoSquared3; fun_prop

theorem conductorDensity_ae {G : Set (E 3)} {P : E 3 → Prop} :
    (∀ᵐ x ∂conductorDensity G, P x) ↔ ∀ᵐ x ∂volume.restrict G, P x := by
  have hm := ENNReal.measurable_ofReal.comp rhoSquared3_measurable
  refine ⟨fun h => ?_,fun h => (withDensity_absolutelyContinuous _ _).ae_le h⟩
  filter_upwards [(ae_withDensity_iff hm).mp h,ae_restrict_of_ae (s := G)
    (radiusHeight_quasi.ae (ae_restrict_mem isOpen_meridianHalf.measurableSet))] with x hx hp
  exact hx (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mp (show 0 < Real.sqrt (rhoSquared3 x) from hp))).ne'

theorem conductorPivot_integral (G : Set (E 3)) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    (∫ p, f p ∂conductorPivotMeasure G) = ∫ x in G, rhoSquared3 x*f (squareCoordinates x) := by
  rw [conductorPivotMeasure,integral_map squareCoordinates_continuous.measurable.aemeasurable hf.aestronglyMeasurable,
    conductorDensity,integral_withDensity_eq_integral_toReal_smul (show Measurable (fun x => ENNReal.ofReal (rhoSquared3 x)) from ENNReal.measurable_ofReal.comp rhoSquared3_measurable)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (rhoSquared3_nonneg _),smul_eq_mul]

theorem conductorPivot_integrable (G : Set (E 3)) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Integrable f (conductorPivotMeasure G) ↔ IntegrableOn (fun x => rhoSquared3 x*f (squareCoordinates x)) G := by
  rw [←(conductor_measure_preserving G).integrable_comp hf.aestronglyMeasurable]
  exact (integrable_withDensity_iff_integrable_smul₀' (ENNReal.measurable_ofReal.comp rhoSquared3_measurable).aemeasurable
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).trans (by simp only [ENNReal.toReal_ofReal (rhoSquared3_nonneg _),smul_eq_mul,comp_apply,IntegrableOn])

theorem conductorPivot_finite {G : Set (E 3)} (hG : Bornology.IsBounded G) (hm : MeasurableSet G) :
    IsFiniteMeasure (conductorPivotMeasure G) := by
  obtain ⟨R,hR,hbound⟩ := hG.exists_pos_norm_le
  have hμ : (volume : Measure (E 3)) G < ⊤ := hG.measure_lt_top
  have hi : IntegrableOn rhoSquared3 G := (integrableOn_const (C := R^2) hμ.ne).mono'
    rhoSquared3_measurable.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (E 3))) hm] with x hx
      have hxr := hbound x hx
      have hh := (sq_le_sq₀ (norm_nonneg x) hR.le).mpr hxr
      rw [Real.norm_eq_abs,abs_of_nonneg (rhoSquared3_nonneg _)]
      rw [norm3_sq] at hh; unfold rhoSquared3; linarith only [hh,sq_nonneg (x 2)])
  constructor
  rw [conductorPivotMeasure,Measure.map_apply_of_aemeasurable squareCoordinates_continuous.measurable.aemeasurable MeasurableSet.univ,
    preimage_univ,conductorDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ rhoSquared3_nonneg)).mp hi.hasFiniteIntegral

/-- A pivot function lifts to a toroidal vector field supported in the conductor. -/
def conductorProbeFun (G : Set (E 3)) (q : ConductorPivot G) (x : E 3) : E 3 :=
  (G.indicator (fun y => q (squareCoordinates y) • rotationGenerator y)) x

theorem conductorProbe_memLp {G : Set (E 3)} (hG : MeasurableSet G) (q : ConductorPivot G) :
    MemLp (conductorProbeFun G q) 2 volume := by
  let v := fun x : E 3 => q (squareCoordinates x) • rotationGenerator x
  have hm : Measurable v := ((Lp.stronglyMeasurable q).measurable.comp squareCoordinates_continuous.measurable).smul
    (show Measurable rotationGenerator by unfold rotationGenerator; fun_prop)
  have he (x) : ‖v x‖^2 = rhoSquared3 x*(q (squareCoordinates x))^2 := by
    rw [show v x = _ from rfl,norm_smul,mul_pow,rotationGenerator_norm_sq,Real.norm_eq_abs,sq_abs,mul_comm]
  have hi := (conductorPivot_integrable G ((Lp.stronglyMeasurable q).measurable.pow_const 2)).mp
    ((memLp_two_iff_integrable_sq (Lp.memLp q).aestronglyMeasurable).mp (Lp.memLp q))
  apply (memLp_indicator_iff_restrict hG.nullMeasurableSet).mpr
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  change Integrable (fun x => ‖v x‖^2) (volume.restrict G)
  simpa only [he,IntegrableOn] using hi

def conductorProbe {G : Set (E 3)} (hG : MeasurableSet G) (q : ConductorPivot G) : Field :=
  (conductorProbe_memLp hG q).toLp _

theorem conductorProbe_ae {G : Set (E 3)} (hG : MeasurableSet G) (q : ConductorPivot G) :
    conductorProbe hG q =ᵐ[volume] conductorProbeFun G q := (conductorProbe_memLp hG q).coeFn_toLp

theorem conductorProbe_norm {G : Set (E 3)} (hG : MeasurableSet G) (q : ConductorPivot G) :
    ‖conductorProbe hG q‖ = ‖q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←field_energy_integral,real_L2_norm_sq,conductorPivot_integral G ((Lp.stronglyMeasurable q).measurable.pow_const 2),←integral_indicator hG]
  apply integral_congr_ae
  filter_upwards [conductorProbe_ae hG q] with x hx
  by_cases hy : x ∈ G
  · simp [hx,conductorProbeFun,hy,norm_smul,mul_pow,rotationGenerator_norm_sq,Real.norm_eq_abs,sq_abs,mul_comm]
  · simp [hx,conductorProbeFun,hy]

/-- The isometry retains the physical normalization of arbitrary conductor probes. -/
def conductorProbeLift {G : Set (E 3)} (hG : MeasurableSet G) : ConductorPivot G →ₗᵢ[ℝ] Field where
  toFun := conductorProbe hG
  norm_map' := conductorProbe_norm hG
  map_add' a b := by
    apply Lp.ext
    have h := conductorDensity_ae.mp ((conductor_measure_preserving G).quasiMeasurePreserving.ae (Lp.coeFn_add a b))
    filter_upwards [conductorProbe_ae hG (a+b),Lp.coeFn_add (conductorProbe hG a) (conductorProbe hG b),
      conductorProbe_ae hG a,conductorProbe_ae hG b,(ae_restrict_iff' hG).mp h] with x hab ha h₁ h₂ hi
    change conductorProbe hG (a+b) x = (conductorProbe hG a + conductorProbe hG b) x
    rw [hab,ha,Pi.add_apply,h₁,h₂]
    by_cases hx : x ∈ G
    · simp only [conductorProbeFun,indicator_of_mem hx,hi hx,Pi.add_apply,add_smul]
    · simp [conductorProbeFun,hx]
  map_smul' k a := by
    apply Lp.ext
    have h := conductorDensity_ae.mp ((conductor_measure_preserving G).quasiMeasurePreserving.ae (Lp.coeFn_smul k a))
    filter_upwards [conductorProbe_ae hG (k • a),Lp.coeFn_smul k (conductorProbe hG a),conductorProbe_ae hG a,
      (ae_restrict_iff' hG).mp h] with x hab ha h₁ hi
    by_cases hx : x ∈ G
    · simp [hab,ha,h₁,conductorProbeFun,hx,hi hx,smul_smul]
    · simp [hab,ha,h₁,conductorProbeFun,hx]

/-- Smooth scalar functions compactly supported in the open meridional conductor
form a dense test family for its full pivot measure. -/
def smoothPivotCore {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    (ν : Measure X) (D : Set X) : Submodule ℝ (Lp ℝ 2 ν) where
  carrier := {q | ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ D ∧ q =ᵐ[ν] g}
  zero_mem' := ⟨0,contDiff_const,HasCompactSupport.zero,by simp,Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro a b ⟨f,hf,hk,hs,ha⟩ ⟨g,hg,hl,ht,hb⟩
    exact ⟨f+g,hf.add hg,hk.add hl,(tsupport_binop_subset (·+·) (zero_add (0:ℝ)) f g).trans
      (union_subset hs ht),(Lp.coeFn_add a b).trans (ha.add hb)⟩
  smul_mem' := by
    rintro k a ⟨f,hf,hK,hs,ha⟩
    exact ⟨k • f,hf.const_smul k,hK.smul_left,(tsupport_smul_subset_right (fun _ => k) f).trans hs,
      (Lp.coeFn_smul k a).trans (ha.const_smul _)⟩

theorem smoothPivotCore_dense {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hfull : ∀ᵐ p ∂ν, p ∈ D) : Dense (smoothPivotCore ν D : Set (Lp ℝ 2 ν)) := by
  let S := smoothPivotCore ν D
  have hbot : Sᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro q hq
    change q = 0
    apply (Lp.eq_zero_iff_ae_eq_zero).mpr
    have htest := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := ν)
      (((Lp.memLp q).integrable (by norm_num)).locallyIntegrable.locallyIntegrableOn D)
    apply hfull.mp
    apply htest
    intro g hg hK hs
    have hm := hg.continuous.memLp_of_hasCompactSupport (p := 2) (μ := ν) hK
    let v := hm.toLp g
    have hv : v ∈ S := ⟨g,hg,hK,hs,hm.coeFn_toLp⟩
    have hh : inner ℝ v q = 0 := hq v hv
    rw [L2.inner_def] at hh
    apply Eq.trans _ hh
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    change g x • q x = inner ℝ (v x) (q x)
    change v x = _ at hx
    rw [hx,Real.inner_apply,smul_eq_mul,mul_comm]
  have htop : S.topologicalClosure = ⊤ := by rw [←S.orthogonal_orthogonal_eq_closure,hbot,Submodule.bot_orthogonal_eq_top]
  intro q
  change q ∈ S.topologicalClosure
  rw [htop]; trivial

def openMeridianConductor (G : Set (E 3)) := meridianSection ⁻¹' G

theorem openMeridianConductor_isOpen {G : Set (E 3)} (hG : IsOpen G) : IsOpen (openMeridianConductor G) :=
  hG.preimage (by unfold meridianSection; fun_prop)

theorem squareCoordinates_mem_conductor {G : Set (E 3)} (geo : Geometry G) (x : E 3) :
    squareCoordinates x ∈ openMeridianConductor G ↔ x ∈ G := by
  obtain ⟨θ,hθ⟩ := meridianSection_on_orbit x
  change meridianSection (rhoSquared3 x,x 2) ∈ G ↔ x ∈ G
  rw [hθ]; exact geo.rotational θ x

theorem conductor_smooth_probes_dense {G : Set (E 3)} (geo : Geometry G) :
    Dense (smoothPivotCore (conductorPivotMeasure G) (openMeridianConductor G) : Set (ConductorPivot G)) := by
  have : IsFiniteMeasure (conductorPivotMeasure G) := conductorPivot_finite geo.bounded geo.isOpen.measurableSet
  apply smoothPivotCore_dense (openMeridianConductor_isOpen geo.isOpen)
  apply (ae_map_iff squareCoordinates_continuous.measurable.aemeasurable (openMeridianConductor_isOpen geo.isOpen).measurableSet).mpr
  exact conductorDensity_ae.mpr ((ae_restrict_mem geo.isOpen.measurableSet).mono (fun x hx => (squareCoordinates_mem_conductor geo x).mpr hx))

/-- On a bounded measurable set a scalar coefficient defines its actual azimuthal
vector potential. -/
theorem bounded_generator_memLp {G : Set (E 3)} (hG : MeasurableSet G) (hb : Bornology.IsBounded G) (w : ScalarField) :
    MemLp (G.indicator (fun x : E 3 => w x • rotationGenerator x)) 2 volume := by
  apply (memLp_indicator_iff_restrict hG.nullMeasurableSet).mpr
  obtain ⟨R,_,hR⟩ := hb.exists_pos_norm_le
  apply (((Lp.memLp w).restrict G).norm.const_mul R).mono'
    ((Lp.stronglyMeasurable w).aestronglyMeasurable.smul (by unfold rotationGenerator; fun_prop))
  filter_upwards [ae_restrict_mem hG] with x hx
  change ‖w x • rotationGenerator x‖ ≤ R*‖w x‖
  rw [norm_smul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_trans _ (hR x hx)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [rotationGenerator_norm_sq,norm3_sq]; unfold rhoSquared3; linarith only [sq_nonneg (x 2)]

theorem conductorPotential_memLp {G : Set (E 3)} (geo : Geometry G) (w : ScalarField) :
    MemLp (G.indicator (fun x : E 3 => w x • rotationGenerator x)) 2 volume :=
  bounded_generator_memLp geo.isOpen.measurableSet geo.bounded w

def conductorPotential {G : Set (E 3)} (geo : Geometry G) (w : ScalarField) : ConductorPivot G :=
  (conductorProbeLift geo.isOpen.measurableSet).toContinuousLinearMap.adjoint ((conductorPotential_memLp geo w).toLp _)

theorem conductorPotential_pair {G : Set (E 3)} (geo : Geometry G) (w : ScalarField) (q : ConductorPivot G) :
    inner ℝ q (conductorPotential geo w) = ∫ x in G, w x*rhoSquared3 x*q (squareCoordinates x) := by
  rw [conductorPotential,ContinuousLinearMap.adjoint_inner_right,L2.inner_def,←integral_indicator geo.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [conductorProbe_ae geo.isOpen.measurableSet q,(conductorPotential_memLp geo w).coeFn_toLp] with x hq hw
  change inner ℝ (conductorProbe geo.isOpen.measurableSet q x) _ = _
  rw [hq,hw]
  by_cases hx : x ∈ G
  · simp [conductorProbeFun,hx,real_inner_smul_left,real_inner_smul_right,rotationGenerator_norm_sq]; ring
  · simp [conductorProbeFun,hx]

theorem meridianProbe_vanishes_off {G : Set (E 3)} (geo : Geometry G) {g : ℝ × ℝ → ℝ}
    (hs : tsupport g ⊆ openMeridianConductor G) (x : E 3) (hx : x ∉ G) : meridianLift g x = 0 := by
  change g (squareCoordinates x) = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => hx ((squareCoordinates_mem_conductor geo x).mp (hs h)))

/-- A smooth conductor coefficient lifts to exactly the vector probe used in Faraday's law. -/
theorem conductorProbeLift_smooth {G : Set (E 3)} (geo : Geometry G) (q : ConductorPivot G)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (hs : tsupport g ⊆ openMeridianConductor G) (hq : q =ᵐ[conductorPivotMeasure G] g) :
    conductorProbeLift geo.isOpen.measurableSet q = testField (azimuthalTest (physicalProfileTest hg hk)) := by
  apply Lp.ext
  have h := conductorDensity_ae.mp ((conductor_measure_preserving G).quasiMeasurePreserving.ae hq)
  filter_upwards [conductorProbe_ae geo.isOpen.measurableSet q,testField_eq_ae (azimuthalTest (physicalProfileTest hg hk)),
    (ae_restrict_iff' geo.isOpen.measurableSet).mp h] with x hq' hg' hi
  change conductorProbe geo.isOpen.measurableSet q x = _
  rw [hq',hg']
  have hf : azimuthalTest (physicalProfileTest hg hk) x = meridianLift g x • rotationGenerator x := by
    ext i; fin_cases i
    · change -(x 1*meridianLift g x) = meridianLift g x*(-x 1); ring
    · change x 0*meridianLift g x = meridianLift g x*x 0; ring
    · change 0 = meridianLift g x*0; ring
  rw [hf]
  by_cases hx : x ∈ G
  · simp only [conductorProbeFun,indicator_of_mem hx,hi hx]; rfl
  · simp [conductorProbeFun,hx,meridianProbe_vanishes_off geo hs x hx]

theorem conductorPotential_smooth_pair {G : Set (E 3)} (geo : Geometry G) (w : ScalarField) (q : ConductorPivot G)
    {g : ℝ × ℝ → ℝ} (hs : tsupport g ⊆ openMeridianConductor G) (hq : q =ᵐ[conductorPivotMeasure G] g) :
    inner ℝ q (conductorPotential geo w) = ∫ x, w x*rhoSquared3 x*meridianLift g x := by
  rw [conductorPotential_pair,←integral_indicator geo.isOpen.measurableSet]
  have h := conductorDensity_ae.mp ((conductor_measure_preserving G).quasiMeasurePreserving.ae hq)
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' geo.isOpen.measurableSet).mp h] with x hi
  by_cases hx : x ∈ G
  · simp only [indicator_of_mem hx,hi hx]; rfl
  · simp [hx,meridianProbe_vanishes_off geo hs x hx]

end Cowling.Weak
