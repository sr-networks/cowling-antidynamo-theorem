module

public import Cowling.WeakToroidalJoule
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

/-! The signed outward flux of a candidate adjoint weight has a uniform rate on
the actual finite collection of cavities, provided its one-sided normal derivative
has the required sign. The normal points out of the conductor. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology

namespace Cowling.Weak

def cavityMeridianBoundary (D : Set (E 3)) : Set (E 2) :=
  {p : E 2 | 0 < p 0 ∧ meridianLine (p 0,p 1) ∈ frontier D}

/-- The physical boundary measure uses meridian arc length and the same azimuthal
factor as the three-dimensional cavity capacity. -/
def cavityBoundaryMeasure (D : Set (E 3)) : Measure (E 2) :=
  ((Measure.hausdorffMeasure 1).restrict (cavityMeridianBoundary D)).withDensity
    (fun p => ENNReal.ofReal (2*Real.pi/p 0))

/-- A local defining function is negative in the conductor. Its gradient points outwards. -/
def conductorOuterNormal {G : Set (E 3)} (geo : Geometry G) (x : E 3) : E 3 := by
  classical
  exact if hx : x ∈ frontier G then
    let f := Classical.choose (Classical.choose_spec (geo.physicalBoundary x hx)).2.2
    ‖gradient f x‖⁻¹ • gradient f x
  else 0

/-- The extension gives the one-sided derivative of the conductor weight at each
surface point. Values of a global weak-gradient representative on a null boundary
do not determine this derivative. -/
structure ConductorWeightExtension {G : Set (E 3)} (W : ToroidalTestWeight G) (D : Set (E 3)) where
  value : E 3 → ℝ
  regular : ∀ x ∈ frontier D, DifferentiableAt ℝ value x
  agrees : ∀ x ∈ frontier D, value =ᶠ[𝓝[G] x] W.value

def cavityNormalSlope {G D : Set (E 3)} (geo : Geometry G) {W : ToroidalTestWeight G}
    (w : ConductorWeightExtension W D) (p : E 2) : ℝ :=
  let x := meridianLine (p 0,p 1)
  fderiv ℝ w.value x (conductorOuterNormal geo x)

/-- This flux uses the trace of the diffusivity from inside the conductor. -/
def cavityWeightFlux {G D : Set (E 3)} (geo : Geometry G) {W : ToroidalTestWeight G}
    (w : ConductorWeightExtension W D) (etaTrace : E 2 → ℝ) : ℝ :=
  ∫ p, etaTrace p*cavityNormalSlope geo w p ∂cavityBoundaryMeasure D

/-- The lower diffusivity bound on a boundary trace gives a time-independent
lower bound on its outward flux if the normal slope is nonnegative. -/
theorem cavityWeightFlux_lower {G D : Set (E 3)} (geo : Geometry G) {W : ToroidalTestWeight G}
    (w : ConductorWeightExtension W D) {η₀ : ℝ} {etaTrace : E 2 → ℝ}
    (hn : ∀ᵐ p ∂cavityBoundaryMeasure D, 0 ≤ cavityNormalSlope geo w p)
    (he : ∀ᵐ p ∂cavityBoundaryMeasure D, η₀ ≤ etaTrace p)
    (hi : Integrable (cavityNormalSlope geo w) (cavityBoundaryMeasure D))
    (hj : Integrable (fun p => etaTrace p*cavityNormalSlope geo w p) (cavityBoundaryMeasure D)) :
    η₀*(∫ p, cavityNormalSlope geo w p ∂cavityBoundaryMeasure D) ≤ cavityWeightFlux geo w etaTrace := by
  rw [cavityWeightFlux,←integral_const_mul]
  exact integral_mono_ae (hi.const_mul η₀) hj ((he.and hn).mono (fun _ h => mul_le_mul_of_nonneg_right h.1 h.2))

/-- One positive rate works for the geometric capacities and the boundary traces
of all diffusivities with the given lower bound. The rate is independent of time
and of the magnetic field. -/
theorem uniform_oriented_cavity_rate {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    (R : Set (E 3) → ℝ) (extW : ∀ D ∈ vacuumComponents G, isToroidalCavity D → ConductorWeightExtension W D) {η₀ d : ℝ}
    (hη : 0 < η₀) (hd : 0 < d)
    (hW : ∀ D (hm : D ∈ vacuumComponents G) (ht : isToroidalCavity D), 0 < R D ∧
      (∀ᵐ p ∂cavityBoundaryMeasure D, 0 ≤ cavityNormalSlope geo (extW D hm ht) p) ∧
      Integrable (cavityNormalSlope geo (extW D hm ht)) (cavityBoundaryMeasure D) ∧
      0 < ∫ p, cavityNormalSlope geo (extW D hm ht) p ∂cavityBoundaryMeasure D) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ ∀ D (hm : D ∈ vacuumComponents G) (ht : isToroidalCavity D) (e : E 2 → ℝ),
      (∀ᵐ p ∂cavityBoundaryMeasure D, η₀ ≤ e p) →
      Integrable (fun p => e p*cavityNormalSlope geo (extW D hm ht) p) (cavityBoundaryMeasure D) →
      δ*(R D*cavityCapacity D) ≤ cavityWeightFlux geo (extW D hm ht) e := by
  classical
  let S := geo.finiteVacuum.toFinset.filter isToroidalCavity
  let low := fun D => if h : D ∈ vacuumComponents G ∧ isToroidalCavity D then
    η₀*(∫ p, cavityNormalSlope geo (extW D h.1 h.2) p ∂cavityBoundaryMeasure D) else 0
  have hmem {D} (h : D ∈ S) : D ∈ vacuumComponents G ∧ isToroidalCavity D :=
    ⟨geo.finiteVacuum.mem_toFinset.mp (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  have hr : ∀ T : Finset (Set (E 3)), T ⊆ S → ∃ a : ℝ, 0 < a ∧ a ≤ d ∧ ∀ D ∈ T, a*(R D*cavityCapacity D) ≤ low D := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨d,hd,le_rfl,by simp⟩
    | @insert D T _ ih =>
      intro hT
      obtain ⟨a,ha,had,hnode⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hT)
      obtain ⟨hm,ht⟩ := hmem (hT (Finset.mem_insert_self D T))
      have hc := mul_pos (hW D hm ht).1 (cavity_mode_memLp geo hm ht.1 ht.2).2
      have hl : 0 < low D := by simpa only [low,dite_eq_left (And.intro hm ht)] using mul_pos hη (hW D hm ht).2.2.2
      refine ⟨min a (low D/(R D*cavityCapacity D)),lt_min ha (div_pos hl hc),(min_le_left ..).trans had,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (le_div_iff₀ hc).mp (min_le_right ..)
      · obtain ⟨hjm,hjt⟩ := hmem (hT (Finset.mem_insert_of_mem hj))
        have hcj := mul_pos (hW j hjm hjt).1 (cavity_mode_memLp geo hjm hjt.1 hjt.2).2
        exact (mul_le_mul_of_nonneg_right (min_le_left ..) hcj.le).trans (hnode j hj)
  obtain ⟨δ,hδ,hle,hnode⟩ := hr S (Finset.Subset.refl _)
  refine ⟨δ,hδ,hle,?_⟩
  intro D hm ht e he hi
  have hj := hnode D (Finset.mem_filter.mpr ⟨geo.finiteVacuum.mem_toFinset.mpr hm,ht⟩)
  simp only [low,dite_eq_left (And.intro hm ht)] at hj
  exact hj.trans (cavityWeightFlux_lower geo (extW D hm ht) (hW D hm ht).2.1 he (hW D hm ht).2.2.1 hi)

/-- This term includes the actual outward weight flux at a toroidal cavity.
The finite-energy absorbing components have zero amplitude. -/
def cavityBoundaryLoss {G : Set (E 3)} (geo : Geometry G) {W : ToroidalTestWeight G}
    (extW : ∀ D ∈ vacuumComponents G, isToroidalCavity D → ConductorWeightExtension W D)
    (e : Set (E 3) → E 2 → ℝ) (ε : ℝ) (b : Field) (D : Set (E 3)) : ℝ := by
  classical
  exact if h : D ∈ vacuumComponents G ∧ isToroidalCavity D then
    cavityWeightFlux geo (extW D h.1 h.2) (e D)*massDensity ε (normalizedCavityMoment D b) else 0

/-- Given the bulk adjoint inequality and the indicated one-sided weight traces,
the bulk term and the signed boundary integrals damp the full mass of the actual
field at one uniform rate. This estimate is the spatial step after Green's formula. -/
theorem uniform_bulk_and_oriented_cavity_damping {G : Set (E 3)} (geo : Geometry G) (W : ToroidalTestWeight G)
    (hw : ∀ᵐ x ∂angularMeasure, 0 ≤ W.value x) (R : Set (E 3) → ℝ)
    (hR : ∀ D ∈ vacuumComponents G, isToroidalCavity D → ∀ᵐ x ∂volume.restrict D, W.value x = R D)
    (extW : ∀ D ∈ vacuumComponents G, isToroidalCavity D → ConductorWeightExtension W D)
    {η₀ d : ℝ} (hη : 0 < η₀) (hd : 0 < d)
    (hW : ∀ D (hm : D ∈ vacuumComponents G) (ht : isToroidalCavity D), 0 < R D ∧
      (∀ᵐ p ∂cavityBoundaryMeasure D, 0 ≤ cavityNormalSlope geo (extW D hm ht) p) ∧
      Integrable (cavityNormalSlope geo (extW D hm ht)) (cavityBoundaryMeasure D) ∧
      0 < ∫ p, cavityNormalSlope geo (extW D hm ht) p ∂cavityBoundaryMeasure D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : Coefficients} {B J : ℝ → Field}, Solution G c B J →
      ∀ t : ℝ, 0 ≤ t → Axisymmetric (B t) → ∀ ε : ℝ, 0 < ε →
      ∀ (q : E 3 → ℝ) (e : Set (E 3) → E 2 → ℝ),
      (∀ᵐ x ∂angularMeasure.restrict G, q x ≤ -d*W.value x) →
      IntegrableOn (fun x => q x*massDensity ε (physicalCirculation (B t) x)) G angularMeasure →
      (∀ D (hm : D ∈ vacuumComponents G) (ht : isToroidalCavity D),
        (∀ᵐ p ∂cavityBoundaryMeasure D, η₀ ≤ e D p) ∧
        Integrable (fun p => e D p*cavityNormalSlope geo (extW D hm ht) p) (cavityBoundaryMeasure D)) →
      (∫ x in G, q x*massDensity ε (physicalCirculation (B t) x) ∂angularMeasure) -
        ∑ D ∈ geo.finiteVacuum.toFinset, cavityBoundaryLoss geo extW e ε (B t) D ≤
        -δ*weightedMass angularMeasure ε W.value (physicalCirculation (B t)) := by
  classical
  obtain ⟨δ,hδ,hle,hr⟩ := uniform_oriented_cavity_rate geo W R extW hη hd hW
  refine ⟨δ,hδ,?_⟩; intro c B J sol t ht ha ε he q e hq hi hb
  let A := physicalCirculation (B t)
  have hreg := weightedMass_integrable he W.value_measurable.aestronglyMeasurable
    (hw.mono (fun x h => And.intro h ((le_abs_self _).trans (W.value_bound x)))) A
  have hbulk : (∫ x in G, q x*massDensity ε (A x) ∂angularMeasure) ≤ -δ*(∫ x in G, W.value x*massDensity ε (A x) ∂angularMeasure) := by
    rw [←integral_const_mul]
    apply integral_mono_ae hi (hreg.integrableOn.const_mul _)
    filter_upwards [hq,ae_restrict_of_ae (s := G) hw] with x h h₀
    have h₁ := h.trans (mul_le_mul_of_nonneg_right (neg_le_neg hle) h₀)
    exact (mul_le_mul_of_nonneg_right h₁ (massDensity_bounds he (A x)).1).trans_eq (mul_assoc ..)
  have hnode : δ*(∑ D ∈ geo.finiteVacuum.toFinset, toroidalNodeMass ε R (B t) D) ≤
      ∑ D ∈ geo.finiteVacuum.toFinset, cavityBoundaryLoss geo extW e ε (B t) D := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum
    intro D hD
    have hm := geo.finiteVacuum.mem_toFinset.mp hD
    by_cases hc : isToroidalCavity D
    · have hh := hr D hm hc (e D) (hb D hm hc).1 (hb D hm hc).2
      have hl := mul_le_mul_of_nonneg_right hh (massDensity_bounds he (normalizedCavityMoment D (B t))).1
      simp only [toroidalNodeMass,ite_eq_left hc,cavityBoundaryLoss,dite_eq_left (And.intro hm hc)]
      linarith only [hl]
    · simp [toroidalNodeMass,cavityBoundaryLoss,hc]
  rw [solution_mass_all_components geo W he hw R hR sol ht ha]
  change (∫ x in G, q x*massDensity ε (A x) ∂angularMeasure)-_ ≤ -δ*((∫ x in G, W.value x*massDensity ε (A x) ∂angularMeasure)+_)
  linarith only [hbulk,hnode]

theorem cavityMeridianBoundary_measurable (D : Set (E 3)) : MeasurableSet (cavityMeridianBoundary D) := by
  have h : Continuous (fun p : E 2 => meridianLine (p 0,p 1)) := by unfold meridianLine; fun_prop
  exact (isOpen_lt continuous_const (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous).measurableSet.inter
    (isClosed_frontier.preimage h).measurableSet

/-- A bounded off-axis cavity has a meridian boundary with positive length.
Its vertical projection contains the heights of a whole open slice of the cavity. -/
theorem cavity_boundary_length_pos {G D : Set (E 3)} (geo : Geometry G) (hD : D ∈ vacuumComponents G)
    (ht : isToroidalCavity D) : 0 < Measure.hausdorffMeasure 1 (cavityMeridianBoundary D) := by
  obtain ⟨x,hx⟩ : D.Nonempty := by obtain ⟨x,hx,rfl⟩ := hD; exact ⟨x,mem_connectedComponentIn hx⟩
  let r := Real.sqrt (rhoSquared3 x)
  have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (rhoSquared3_nonneg x) (ht.2 x hx).symm)
  obtain ⟨θ,hθ⟩ := meridianSection_on_orbit x
  have hpt : meridianLine (r,x 2) ∈ D := by
    have he : meridianLine (r,x 2) = meridianSection (rhoSquared3 x,x 2) := by
      ext i; fin_cases i <;> simp [meridianLine,meridianSection,EuclideanSpace.single,r]
    rw [he,hθ]; exact rotate_vacuum_component geo hD hx θ
  have ho := (vacuumComponent_open_disjoint hD).1
  let U := {z : ℝ | meridianLine (r,z) ∈ D}
  have hu : IsOpen U := ho.preimage (by unfold meridianLine; fun_prop)
  have hproj : U ⊆ (fun p : E 2 => p 1) '' cavityMeridianBoundary D := by
    intro z hz
    let A := {u : ℝ | meridianLine (u,z) ∈ D}
    have hA : IsOpen A := ho.preimage (by unfold meridianLine; fun_prop)
    have hne : A.Nonempty := ⟨r,hz⟩
    obtain ⟨R,_,hR⟩ := ht.1.exists_pos_norm_le
    have hbound : BddAbove A := by
      refine ⟨R,?_⟩; intro u h
      have hcoord := PiLp.norm_apply_le (meridianLine (u,z)) (0 : Fin 3)
      have hval : meridianLine (u,z) 0 = u := by simp [meridianLine,EuclideanSpace.single]
      rw [hval,Real.norm_eq_abs] at hcoord
      exact (le_abs_self _).trans (hcoord.trans (hR _ h))
    let a := sSup A
    have ha : 0 < a := hr.trans_le (le_csSup hbound (show r ∈ A from hz))
    have hnot : a ∉ A := by
      intro h
      obtain ⟨v,hv,hball⟩ := Metric.isOpen_iff.mp hA a h
      have hmem : a+v/2 ∈ Metric.ball a v := by rw [Metric.mem_ball,Real.dist_eq]; rw [add_sub_cancel_left,abs_of_pos (half_pos hv)]; linarith
      have hle := le_csSup hbound (hball hmem)
      change a+v/2 ≤ a at hle; linarith
    have hcl : meridianLine (a,z) ∈ closure D :=
      (show MapsTo (fun u : ℝ => meridianLine (u,z)) A D from fun _ h => h).closure
        (by unfold meridianLine; fun_prop) (csSup_mem_closure hne hbound)
    have hf : meridianLine (a,z) ∈ frontier D := ⟨hcl,fun h => hnot (show meridianLine (a,z) ∈ D from interior_subset h)⟩
    exact ⟨!₂[a,z],⟨ha,hf⟩,rfl⟩
  have hlen := (EuclideanSpace.proj 1 : E 2 →L[ℝ] ℝ).lipschitzWith.hausdorffMeasure_image_le
    (d := 1) (by norm_num) (cavityMeridianBoundary D)
  rw [hausdorffMeasure_real] at hlen
  by_contra! hz
  have hzero := le_antisymm hz bot_le
  rw [hzero,mul_zero] at hlen
  exact (not_lt_of_ge ((measure_mono hproj).trans hlen)) (hu.measure_pos volume ⟨x 2,hpt⟩)

/-- Every actual toroidal cavity has nonzero weighted boundary measure. -/
theorem cavityBoundaryMeasure_ne_zero {G D : Set (E 3)} (geo : Geometry G) (hD : D ∈ vacuumComponents G)
    (ht : isToroidalCavity D) : cavityBoundaryMeasure D ≠ 0 := by
  let μ : Measure (E 2) := (Measure.hausdorffMeasure 1).restrict (cavityMeridianBoundary D)
  have hμ : μ ≠ 0 := by
    intro hz
    have h := congrArg (fun m : Measure (E 2) => m univ) hz
    simp [μ] at h
    exact (cavity_boundary_length_pos geo hD ht).ne' h
  let _ : NeZero μ := ⟨hμ⟩
  let f := fun p : E 2 => ENNReal.ofReal (2*Real.pi/p 0)
  have hmeas : Measurable f := by unfold f; fun_prop
  intro hz
  have hzero := (withDensity_eq_zero_iff (μ := μ) hmeas.aemeasurable).mp hz
  have hpos : ∀ᵐ p ∂μ, 0 < f p := by
    filter_upwards [ae_restrict_mem (μ := Measure.hausdorffMeasure 1) (cavityMeridianBoundary_measurable D)] with p hp
    exact ENNReal.ofReal_pos.mpr (div_pos (mul_pos (by norm_num) Real.pi_pos) hp.1)
  obtain ⟨p,hp,hz'⟩ := (hpos.and hzero).exists
  exact hp.ne' hz'

/-- A strictly positive integrable one-sided normal derivative gives a strictly
positive integrated slope on a toroidal cavity. -/
theorem cavityNormalSlope_integral_pos {G D : Set (E 3)} (geo : Geometry G) (hD : D ∈ vacuumComponents G)
    (ht : isToroidalCavity D) {W : ToroidalTestWeight G} (w : ConductorWeightExtension W D)
    (hi : Integrable (cavityNormalSlope geo w) (cavityBoundaryMeasure D))
    (hn : ∀ᵐ p ∂cavityBoundaryMeasure D, 0 < cavityNormalSlope geo w p) :
    0 < ∫ p, cavityNormalSlope geo w p ∂cavityBoundaryMeasure D := by
  let _ : NeZero (cavityBoundaryMeasure D) := ⟨cavityBoundaryMeasure_ne_zero geo hD ht⟩
  apply (integral_pos_iff_support_of_nonneg_ae (hn.mono (fun _ h => h.le)) hi).mpr
  have he : Function.support (cavityNormalSlope geo w) =ᵐ[cavityBoundaryMeasure D] univ :=
    hn.mono (fun _ h => by simp [Function.mem_support,h.ne'])
  rw [measure_congr he]
  exact pos_iff_ne_zero.mpr (NeZero.ne _)

end Cowling.Weak
