module

public import Cowling.WeakCurlInterpolation
public import Cowling.WeakComponentEnergy

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology
namespace Cowling.Weak

/-- The first moment of the physical toroidal field is controlled by the
unsigned circulation mass. The common radius covers the conductor and every
bounded off-axis vacuum component. -/
theorem toroidal_first_moment {G : Set (E 3)} (geo : Geometry G) :
    ∃ R : ℝ, 0 < R ∧ ∀ {b j : Field}, CurlGraph G b j → Axisymmetric b →
      (∀ᵐ x ∂volume, R < ‖x‖ → azimuthalProjection b x = 0) ∧
      ∀ W : ToroidalTestWeight G, (∀ᵐ x ∂angularMeasure, 1 ≤ W.value x) →
        let m := fun x => W.value x*|physicalCirculation b x|
        Integrable m angularMeasure ∧ (∫ x, ‖azimuthalProjection b x‖) ≤ R*(∫ x, m x ∂angularMeasure) := by
  let s := toroidalCavities geo
  let U := G ∪ ⋃ D ∈ s, D
  have hcomp {D} (h : D ∈ s) := (mem_toroidalCavities geo).mp h
  have hU : MeasurableSet U := (geo.isOpen.union (isOpen_biUnion (fun D h => (vacuumComponent_open_disjoint (hcomp h).1).1))).measurableSet
  have hb : Bornology.IsBounded U := geo.bounded.union ((Bornology.isBounded_biUnion_finset s).mpr (fun D h => (hcomp h).2.1))
  obtain ⟨R,hR,hr⟩ := hb.exists_pos_norm_le
  refine ⟨R,hR,?_⟩
  intro b j hg ha
  let v := azimuthalProjection b
  have hvg := (axisymmetric_component_graphs hg ha).1
  have hvs := toroidal_graph_support geo hvg (axisymmetric_azimuthal_projection ha) (azimuthal_projection_fixed b)
  refine ⟨hvs.mono (fun x h hx => h (fun hm => hx.not_ge (hr x hm))),?_⟩
  intro W hw
  obtain ⟨q,hq,_⟩ := toroidal_angular_current_bound hg ha
  have hre := azimuthalProjection_ae b
  have hqo : ∀ᵐ x ∂volume, x ∉ U → q x = 0 := by
    filter_upwards [hvs,hre,hq] with x hz hv hq'
    intro hx
    have h := congrArg (fun z => inner ℝ z (unitCavityField x)) ((hv.symm).trans (hz hx))
    simpa only [hq',angularCoefficient,azimuthalPart,real_inner_smul_left,real_inner_self_eq_norm_sq,
      unitCavityField_norm_sq,inner_zero_left,div_eq_mul_inv] using h
  have hqI : Integrable (fun x => |q x|) volume := by
    let : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
    have hi : IntegrableOn (fun x => |q x|) U := ((Lp.memLp q).restrict U).abs.integrable (by norm_num)
    apply (hi.integrable_indicator hU).congr
    filter_upwards [hqo] with x hx
    by_cases h : x ∈ U <;> simp [h,hx]
  have hIw : Integrable (fun x => W.value x*|q x|) volume := by
    have hm : AEStronglyMeasurable (fun x => W.value x*|q x|) volume := by
      simpa only [Pi.mul_def,Real.norm_eq_abs] using (W.value_measurable.mul (Lp.stronglyMeasurable q).measurable.norm).aestronglyMeasurable
    apply (hqI.const_mul W.bound).mono' hm
    filter_upwards with x
    change ‖W.value x*|q x|‖ ≤ W.bound*|q x|
    rw [Real.norm_eq_abs,abs_mul,abs_abs]
    exact mul_le_mul_of_nonneg_right (W.value_bound x) (abs_nonneg _)
  have hmeasure : (fun x => (rhoSquared3 x)⁻¹*(W.value x*|physicalCirculation b x|)) =ᵐ[volume]
      fun x => W.value x*|q x| := by
    filter_upwards [hq,angularMeasure_ae_iff.mp (circulationField_ae b)] with x hx hA
    change physicalCirculation b x = _ at hA
    rw [hx,hA,angularCoefficient,abs_div,abs_of_nonneg (rhoSquared3_nonneg _)]
    ring
  have hρ : Measurable (fun x => ENNReal.ofReal (rhoSquared3 x)⁻¹) := by unfold rhoSquared3; fun_prop
  constructor
  · apply (integrable_withDensity_iff_integrable_smul₀' hρ.aemeasurable (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
    simpa only [ENNReal.toReal_ofReal (inv_nonneg.mpr (rhoSquared3_nonneg _)),smul_eq_mul] using hIw.congr hmeasure.symm
  · rw [angularMeasure_integral]; simp only [smul_eq_mul]
    rw [integral_congr_ae hmeasure,←integral_const_mul]
    obtain ⟨_,_,hbU⟩ := bounded_region_norm_integral hU hb
    have hiv : Integrable (fun x => ‖v x‖) volume := by
      apply ((hbU v).1.integrable_indicator hU).congr
      filter_upwards [hvs] with x hx
      by_cases hh : x ∈ U
      · exact indicator_of_mem hh _
      · rw [indicator_of_notMem hh]; change 0 = ‖azimuthalProjection b x‖; rw [hx hh,norm_zero]
    apply integral_mono_ae hiv (hIw.const_mul R)
    filter_upwards [hre,hq,hvs,hqo,angularMeasure_ae_iff.mp hw] with x hv hq' hz hqz hw'
    by_cases h : x ∈ U
    · have hgen : ‖rotationGenerator x‖ ≤ R := by
        apply (sq_le_sq₀ (norm_nonneg _) hR.le).mp
        have hh := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr (hr x h)
        rw [rotationGenerator_norm_sq,norm3_sq] at *; unfold rhoSquared3; linarith only [hh,sq_nonneg (x 2)]
      change ‖azimuthalProjection b x‖ ≤ R*(W.value x*|q x|)
      rw [hv,azimuthalPart_eq_generator,←hq',norm_smul,Real.norm_eq_abs,mul_comm |q x|]
      have hh : |q x| ≤ W.value x*|q x| := by simpa using mul_le_mul_of_nonneg_right hw' (abs_nonneg (q x))
      exact mul_le_mul hgen hh (abs_nonneg _) hR.le
    · simp [v,hz h,hqz h]

/-- On every allowed geometry the full toroidal energy is bounded by an
arbitrarily small multiple of meridional Joule dissipation and the square of
the weighted circulation mass, including all cavity storage. -/
theorem geometry_toroidal_interpolation {G : Set (E 3)} (geo : Geometry G) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b j : Field}, CurlGraph G b j → Axisymmetric b →
      ∀ W : ToroidalTestWeight G, (∀ᵐ x ∂angularMeasure, 1 ≤ W.value x) →
        ‖azimuthalProjection b‖^2 ≤ ε*‖meridionalProjection j‖^2+
          C*(∫ x, W.value x*|physicalCirculation b x| ∂angularMeasure)^2 := by
  obtain ⟨R,hR,hfirst⟩ := toroidal_first_moment geo
  obtain ⟨K,hK,hinterp⟩ := bounded_graph_curl_interpolation he
  refine ⟨K*R^2,mul_nonneg hK (sq_nonneg _),?_⟩
  intro b j hg ha W hw
  obtain ⟨hzero,h⟩ := hfirst hg ha
  have hi := hinterp (axisymmetric_component_graphs hg ha).1 R hzero
  have hN := (h W hw).2
  have hs := (sq_le_sq₀ (integral_nonneg (fun _ => norm_nonneg _)) ((integral_nonneg (fun _ => norm_nonneg _)).trans hN)).mpr hN
  exact hi.trans (add_le_add (le_refl _) (by nlinarith only [mul_le_mul_of_nonneg_left hs hK]))

end Cowling.Weak
