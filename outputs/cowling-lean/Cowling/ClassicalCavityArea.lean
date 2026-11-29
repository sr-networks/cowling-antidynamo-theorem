module

public import Cowling.ClassicalGeometricVacuum
public import Cowling.ClassicalGaussGreen
public import Cowling.ClassicalCavityFluxBound

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Smooth physical geometry gives the actual off-axis vacuum components
a finite numbering. The amplitude function keeps its original component
index while the scalar equations use the induced finite numbering. The
intrinsic formulation integrates the normal flux against the wall measure. -/
def physicalCavityFamily {G : Set (E 3)} (geo : Geometry G) (C : ↥(toroidalCavities geo) → ℝ → ℝ) : CavityFamily where
  count := (toroidalCavities geo).card
  crossSection j := positiveVacuumSection ((toroidalCavities geo).equivFin.symm j).val
  amplitude j := C ((toroidalCavities geo).equivFin.symm j)
  curveCount _ := 0
  curve _ k := Fin.elim0 k

/-- The canonical finite indexing gives the physical section identification
on every allowed geometry, including the empty family of off-axis cavities. -/
def physicalCavityFamily.sections {G : Set (E 3)} (geo : Geometry G) (C : ↥(toroidalCavities geo) → ℝ → ℝ) :
    PhysicalCavitySections geo (physicalCavityFamily geo C) := ⟨(toroidalCavities geo).equivFin.symm,fun _ => rfl⟩

/-- A physical section carries its actual smooth planar boundary and a
strict radial gap. Each section is open, bounded, connected and nonempty. -/
theorem actual_cavity_section_geometry {G : Set (E 3)} (geo : Geometry G) (V : ↥(toroidalCavities geo)) :
    let D := positiveVacuumSection V.val
    IsOpen D ∧ Bornology.IsBounded D ∧ IsConnected D ∧ SmoothBoundary D ∧ ∃ δ > 0, ∀ p ∈ closure D, δ ≤ p 0 := by
  obtain ⟨hv,ha⟩ := (mem_toroidalCavities geo).mp V.property
  refine ⟨(vacuumComponent_open_disjoint hv).1.preimage meridian_physical_continuous |>.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous),
    off_axis_section_bounded ha.1,?_,off_axis_section_smooth geo hv ha,off_axis_section_gap geo hv ha⟩
  rw [off_axis_section_image geo hv ha.2]
  exact (physical_component_connected hv).image _ physical_meridian_continuous.continuousOn

/-- The planar reciprocal-radius integral is finite and strictly positive
on every nonempty bounded off-axis cavity. -/
theorem physical_section_capacity {D : Set (E 2)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hn : D.Nonempty) {δ : ℝ} (hδ : 0 < δ) (gap : ∀ p ∈ D, δ ≤ p 0) :
    IntegrableOn (fun p : E 2 => (p 0)⁻¹) D ∧ 0 < ∫ p in D, (p 0)⁻¹ := by
  have mea := (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous.measurable.inv
  have mfin := hb.measure_lt_top (μ := volume)
  have hi : IntegrableOn (fun p : E 2 => (p 0)⁻¹) D := by
    apply (integrableOn_const (C := δ⁻¹) mfin.ne).mono' mea.aestronglyMeasurable
    apply ae_restrict_of_forall_mem ho.measurableSet
    intro p hp
    change ‖(p 0)⁻¹‖ ≤ δ⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hδ.le.trans (gap _ hp)))]
    exact inv_anti₀ hδ (gap p hp)
  refine ⟨hi,(setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem ho.measurableSet (fun x hx => inv_nonneg.mpr (hδ.le.trans (gap x hx)))) hi).mpr ?_⟩
  have eq : Function.support (fun p : E 2 => (p 0)⁻¹) ∩ D = D :=
    inter_eq_right.mpr (fun p hp => inv_ne_zero (hδ.trans_le (gap p hp)).ne')
  simpa only [eq] using ho.measure_pos volume hn

theorem physicalCavityFamily.finite_positive_capacities {G : Set (E 3)} (geo : Geometry G)
    (C : ↥(toroidalCavities geo) → ℝ → ℝ) : (physicalCavityFamily geo C).FinitePositiveCapacities := by
  intro j
  obtain ⟨ho,hb,hn,_,δ,hδ,gap⟩ := actual_cavity_section_geometry geo ((toroidalCavities geo).equivFin.symm j)
  exact physical_section_capacity ho hb hn.nonempty hδ (fun x hx => gap x (subset_closure hx))

theorem PhysicalCavitySections.finite_positive_capacities {G : Set (E 3)} {geo : Geometry G} {c : CavityFamily}
    (P : PhysicalCavitySections geo c) : c.FinitePositiveCapacities := by
  intro j
  obtain ⟨δ,hδ,H⟩ := P.domains.gap j
  obtain ⟨ho,hb,hc,_⟩ := P.domains.cavity j
  exact physical_section_capacity ho hb hc.nonempty hδ (fun p hp => H p (subset_closure hp))

/-- The finite measure and outward normal on a numbered physical section
are chosen from its smooth geometry. -/
def PhysicalCavitySections.area {G : Set (E 3)} {geo : Geometry G} {c : CavityFamily}
    (P : PhysicalCavitySections geo c) (j : Fin c.count) : ConductorWallArea (c.crossSection j) (P.domains.cavity j).2.2.2 :=
  (smooth_conductor_gauss_green (P.domains.cavity j).1 (P.domains.cavity j).2.2.2 (P.domains.cavity j).2.1).some

/-- Every actual meridional cavity has a finite outward wall measure
given by Gauss–Green. The choice depends only on the physical section. -/
def physicalCavityArea {G : Set (E 3)} (geo : Geometry G) (V : ↥(toroidalCavities geo)) :
    ConductorWallArea (positiveVacuumSection V.val) (actual_cavity_section_geometry geo V).2.2.2.1 :=
  (smooth_conductor_gauss_green (actual_cavity_section_geometry geo V).1
    (actual_cavity_section_geometry geo V).2.2.2.1 (actual_cavity_section_geometry geo V).2.1).some

/-- The signed flux uses the outward unit normal of the cavity itself. -/
def ConductorWallArea.normalFlux {D : Set (E 2)} {hw : SmoothBoundary D} (A : ConductorWallArea D hw)
    (F : E 2 → E 2) : ℝ := ∫ x, inner ℝ (A.normal x) (F x) ∂(A.measure : Measure (E 2))

/-- The physical cavity law equates the derivative of the measured
circulation to the sum of the two signed outward surface fluxes. -/
def PhysicalCavitySections.SurfaceFaradayEquation {d : PhysicalData} {geo : Geometry d.conductor} {c : CavityFamily}
    (P : PhysicalCavitySections geo c) : Prop :=
  ∀ j t, 0 < t → c.capacity j * deriv (c.amplitude j) t =
    (P.area j).normalFlux (d.toroidalFlux t) + (P.area j).normalFlux (d.sourceFlux t)

/-- The flux of a clockwise rotation of a planar one-form is its
positively oriented boundary circulation. -/
theorem ConductorWallArea.curl_eq_normal_flux {D : Set (E 2)} {hw : SmoothBoundary D} (A : ConductorWallArea D hw)
    {e : E 2 → E 2} (he : ContDiff ℝ 1 e) :
    (∫ x in D, cavityPlanarCurl e x) = A.normalFlux (fun p => cavityRotation (e p)) := by
  apply Eq.trans _ (A.gauss _ (cavityRotation.contDiff.comp he))
  apply integral_congr_ae
  filter_upwards with p
  · have h : (cavityRotation ∘ e) = fun x => !₂[e x 1,-e x 0] := funext (fun x => cavity_rotation_apply (e x))
    rw [h,divergence,Fin.sum_univ_two]
    change _ = spatialPartial 0 (fun x => e x 1) p + spatialPartial 1 (fun x => -(e x 0)) p
    rw [show spatialPartial 1 (fun x => -(e x 0)) p = -spatialPartial 1 (fun x => e x 0) p by simp [spatialPartial]]
    simp [cavityPlanarCurl,sub_eq_add_neg]

end Cowling
