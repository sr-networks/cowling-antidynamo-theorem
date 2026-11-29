module

public import Cowling.ClassicalCavityShearDecay
public import Cowling.ClassicalToroidalCaccioppoli

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A fixed point on each active cavity wall recovers its circulation
amplitude for every nonnegative time. The coefficient is the positive
squared radius at that point. -/
theorem PhysicalCavitySections.amplitude_wall_sample {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (j : Fin c.count) :
    ∃ y ∈ frontier d.conductor5, ∃ R > (0:ℝ), ∀ t ≥ (0:ℝ), c.amplitude j t = R*d.qInterior t y := by
  let D := c.crossSection j
  have hd := P.domains.cavity j
  have notAll : D ≠ univ := by
    intro h
    have h₀ : (0 : E 2) ∈ c.crossSection j := by change (0 : E 2) ∈ D; rw [h]; exact mem_univ _
    rw [P.section_eq] at h₀
    exact (lt_irrefl (0:ℝ)) (show 0 < (0 : E 2) 0 from h₀.2)
  obtain ⟨p,hp⟩ := nonempty_frontier_iff.mpr ⟨hd.2.2.1.nonempty,notAll⟩
  obtain ⟨hp₀,hy⟩ := P.lifted_wall_point j hp
  refine ⟨meridionalPoint p,hy,(p 0)^2,sq_pos_of_pos hp₀,?_⟩
  intro t ht
  let M := fun z : E 2 => (z 0)^2*d.q t (meridionalPoint z)
  have mj : Continuous meridionalPoint := meridianLiftLinear.continuous.congr meridianLiftLinear_apply
  have mc : Continuous M := ((EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).continuous.pow 2).mul ((htr t ht).2.comp mj)
  have hcomp := (mem_toroidalCavities geo).mp (P.component j).property
  have eq : EqOn M (fun _ => c.amplitude j t) D := by
    intro x hx
    have hv : x ∈ positiveVacuumSection (P.component j).val := by rw [←P.section_eq]; exact hx
    have rpos : 0 < x 0 := hv.2
    have hout := meridional_point_in_vacuum d geo (physical_component_vacuum hcomp.1 hv.1)
    rw [nonnegative_meridian_slice rpos.le] at hout
    obtain ⟨proj,rho⟩ := meridian_lift_section rpos.le
    change (x 0)^2*d.q t (meridionalPoint x) = _
    rw [(vac t ht _ hout).1 j (proj.symm ▸ hx),rho]
    field_simp [rpos.ne']
  have hpEq := eq.of_subset_closure mc.continuousOn continuousOn_const subset_closure (Subset.rfl) (frontier_subset_closure hp)
  change (p 0)^2*d.q t (meridionalPoint p) = c.amplitude j t at hpEq
  rw [(hm t ht _ (frontier_subset_closure hy)).2,hpEq]

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.amplitude_wall_sample {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (j : Fin c.count) :
    ∃ y ∈ frontier d.conductor5, ∃ R > (0:ℝ), ∀ t ≥ (0:ℝ), c.amplitude j t = R*d.qInterior t y :=
  P.sections.amplitude_wall_sample (d := d) vac htr hm j

/-- Joint first-order regularity of the actual conductor scalar gives
continuous differentiability of the cavity amplitudes at every positive
time. This follows from magnetic matching and the fixed wall samples. -/
theorem PhysicalCavitySections.amplitude_time_c1 {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (reg : d.ToroidalPowerRegularity)
    (j : Fin c.count) {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 1 (c.amplitude j) t := by
  obtain ⟨y,hy,R,_,eq⟩ := P.amplitude_wall_sample vac htr hm j
  have jc := (reg.joint t ht y (frontier_subset_closure hy)).comp t (contDiffAt_id.prodMk contDiffAt_const)
  exact (contDiffAt_const.mul jc : ContDiffAt ℝ 1 (fun s => R*d.qInterior s y) t).congr_of_eventuallyEq
    (mem_of_superset (Ioi_mem_nhds ht) (fun s hs => eq s (le_of_lt hs)))

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.amplitude_time_c1 {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (reg : d.ToroidalPowerRegularity)
    (j : Fin c.count) {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 1 (c.amplitude j) t :=
  P.sections.amplitude_time_c1 (d := d) vac htr hm reg j ht

end Cowling
