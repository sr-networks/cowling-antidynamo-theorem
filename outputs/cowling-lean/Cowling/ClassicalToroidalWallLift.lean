module

public import Cowling.ClassicalToroidalWindowData

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Taking the positive-radius physical representative commutes with membership
in the closed conductor, including points that lie on the rotation axis. -/
theorem PhysicalData.physical_slice_closed_conductor (d : PhysicalData) (geo : Geometry d.conductor) (y : E 5) :
    physicalSlice y ∈ closure d.conductor ↔ y ∈ closure d.conductor5 := by
  have hl : Continuous liftPhysical := physicalLiftLinear.continuous.congr physicalLiftLinear_apply
  have hs : Continuous physicalSlice := by unfold physicalSlice rho5 rhoSquared5; fun_prop
  refine ⟨fun h => ?_,fun h => (show MapsTo physicalSlice d.conductor5 d.conductor from fun _ z => z).closure hs h⟩
  have z := (show MapsTo liftPhysical d.conductor d.conductor5 from fun x hx => (d.mem_lift_conductor geo x).mpr hx).closure hl h
  have hr : rhoSquared5 (liftPhysical (physicalSlice y)) = rhoSquared5 y := by
    rw [slice_radius]
    change (rho5 y)^2+0^2 = _
    rw [zero_pow (by decide),add_zero]
    exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  obtain ⟨R,hR,rot⟩ := lifted_radius_isometry hr (show liftPhysical (physicalSlice y) 4 = y 4 from rfl)
  have map : MapsTo R d.conductor5 d.conductor5 := fun p hp => by
    have eq : physicalSlice (R p) = physicalSlice p := by simp only [physicalSlice,rho5,(rot p).1,(rot p).2]
    change physicalSlice (R p) ∈ d.conductor
    rwa [eq]
  exact hR ▸ map.closure R.continuous z

/-- Each active cavity has a fixed smooth five-dimensional boundary lifting.
The sum with the physical circulations agrees with the actual scalar in the
closed vacuum and with its conductor-side value on every wall. -/
theorem PhysicalCavitySections.smooth_toroidal_wall_lifts {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) :
    ∃ ψ : Fin c.count → E 5 → ℝ, (∀ j, ContDiff ℝ ∞ (ψ j)) ∧ ∀ t ≥ (0:ℝ),
      let H (y : E 5) := ∑ j, c.amplitude j t*ψ j y
      EqOn H (d.q t) (closure (closure d.conductor5)ᶜ) ∧ EqOn H (d.qInterior t) (frontier d.conductor5) := by
  classical
  let D := fun j => (P.component j).val
  have hD (j) : D j ∈ vacuumComponents d.conductor ∧ isToroidalCavity (D j) := (mem_toroidalCavities geo).mp (P.component j).property
  choose χ hχ haxis hother using fun j => exists_cavity_cutoff geo (hD j).1 (hD j).2.1 (hD j).2.2
  choose g hsm _hgk hval using fun j => unit_circulation_profile (χ j) (haxis j)
  let ψ := fun j (y : E 5) => g j (rhoSquared5 y,y 4)
  have smooth (j) : ContDiff ℝ ∞ (ψ j) := (hsm j).comp (by unfold rhoSquared5; fun_prop)
  have value (j) (y : E 5) : ψ j y = χ j (physicalSlice y)/rhoSquared5 y := hval j _
  have sect (j) (y : E 5) : meridian5 y ∈ c.crossSection j ↔ physicalSlice y ∈ D j := by
    rw [P.section_eq]
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    have hr := (hD j).2.2 _ h
    change 0 < rho5 y
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (fun h₀ => hr (by change (rho5 y)^2+0^2 = 0; rw [←h₀]; norm_num))
  refine ⟨ψ,smooth,?_⟩
  intro t ht H
  have h := vac t ht
  have hH : Continuous H := continuous_finsetSum _ (fun j _ => continuous_const.mul (smooth j).continuous)
  have eq : EqOn H (d.q t) (closure d.conductor5)ᶜ := by
    intro y hy
    obtain ⟨active,ordinary⟩ := h y hy
    change (∑ j, c.amplitude j t*ψ j y) = d.q t y
    by_cases he : ∃ j, physicalSlice y ∈ D j
    · obtain ⟨j,hj⟩ := he
      rw [Finset.sum_eq_single j]
      · rw [value,(hχ j _ (subset_closure hj)).self_of_nhds,active j ((sect j y).mpr hj),mul_one_div]
      · intro i _ hij
        have distinct : D j ≠ D i := fun eq => hij (P.component.injective (Subtype.ext eq.symm))
        rw [value,image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp (hother i (D j) (hD j).1 distinct) (subset_closure hj)),zero_div,mul_zero]
      · simp
    · have outside : physicalSlice y ∈ (closure d.conductor)ᶜ := fun hc => hy ((d.physical_slice_closed_conductor geo y).mp hc)
      let S := connectedComponentIn (closure d.conductor)ᶜ (physicalSlice y)
      have hs : physicalSlice y ∈ S := mem_connectedComponentIn outside
      have hS : S ∈ vacuumComponents d.conductor := ⟨_,outside,rfl⟩
      rw [ordinary (fun j h => he ⟨j,(sect j y).mp h⟩)]
      exact Finset.sum_eq_zero (fun j _ => by
        have other : S ≠ D j := fun eq => he ⟨j,eq ▸ hs⟩
        rw [value,image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp (hother j S hS other) (subset_closure hs)),zero_div,mul_zero])
  have cl : EqOn H (d.q t) (closure (closure d.conductor5)ᶜ) := eq.of_subset_closure hH.continuousOn (htr t ht).2.continuousOn subset_closure (Subset.rfl)
  have wall := smooth_vacuum_frontier (d.lifted_conductor_open_bounded geo).1 geo.liftedBoundary
  exact ⟨cl,fun y hy => (cl (frontier_subset_closure (wall.symm ▸ hy))).trans (hm t ht y (frontier_subset_closure hy)).2.symm⟩

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.smooth_toroidal_wall_lifts {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) :
    ∃ ψ : Fin c.count → E 5 → ℝ, (∀ j, ContDiff ℝ ∞ (ψ j)) ∧ ∀ t ≥ (0:ℝ),
      let H (y : E 5) := ∑ j, c.amplitude j t*ψ j y
      EqOn H (d.q t) (closure (closure d.conductor5)ᶜ) ∧ EqOn H (d.qInterior t) (frontier d.conductor5) :=
  P.sections.smooth_toroidal_wall_lifts (d := d) vac htr hm

end Cowling
