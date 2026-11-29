module

public import Cowling.ClassicalSurfaceFaraday
public import Cowling.ClassicalSurfaceFluxBound
public import Cowling.ClassicalToroidalGradientDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The sum of the componentwise wall bounds controls every signed flux
uniformly over the finite family of physical cavities. -/
def PhysicalCavitySections.totalWallBound {G : Set (E 3)} {geo : Geometry G} {c : CavityFamily}
    (P : PhysicalCavitySections geo c) : ℝ := ∑ j, (P.area j).coordinateBound

theorem PhysicalCavitySections.totalWallBound_nonneg {G : Set (E 3)} {geo : Geometry G} {c : CavityFamily}
    (P : PhysicalCavitySections geo c) : 0 ≤ P.totalWallBound :=
  Finset.sum_nonneg (fun j _ => (P.area j).coordinateBound_nonneg)

theorem PhysicalCavitySections.coordinateBound_le_total {G : Set (E 3)} {geo : Geometry G} {c : CavityFamily}
    (P : PhysicalCavitySections geo c) (j : Fin c.count) : (P.area j).coordinateBound ≤ P.totalWallBound :=
  Finset.single_le_sum (f := fun i => (P.area i).coordinateBound) (fun i _ => (P.area i).coordinateBound_nonneg) (Finset.mem_univ j)

/-- The physical circulation equation controls each time derivative through the
surface measure and the conductor-side toroidal value and gradient. -/
theorem PhysicalCavitySections.rate_estimate_from_surface_equation {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (law : P.SurfaceFaradayEquation (d := d))
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) :
    d.CavityRateEstimate c (fun t j => (P.area j).normalFlux (d.sourceFlux t)) := by
  apply P.cavity_derivative_bound_of_flux P.finite_positive_capacities _ (fun t j => (P.area j).normalFlux (d.toroidalFlux t))
    (fun t ht j => law j t ht) P.totalWallBound_nonneg _ hc reg
  intro t _ j χ m hm point
  have bound := (P.area j).normalFlux_bound (F := fun p => χ • d.toroidalFlux t p)
    (fun p hp => ⟨(point p hp).2,(point p hp).1⟩)
  have scale : (P.area j).normalFlux (fun p => χ • d.toroidalFlux t p) = χ*(P.area j).normalFlux (d.toroidalFlux t) := by
    simp only [ConductorWallArea.normalFlux,real_inner_smul_right,integral_const_mul]
  rw [scale] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (P.coordinateBound_le_total j) hm)

/-- On each actual wall, subtracting the exact differential of the poloidal
flux times angular velocity leaves only angular shear in the rotation estimate. -/
theorem PhysicalCavitySections.surface_shear_decay {d : PhysicalData} {geo : Geometry d.conductor} {c : CavityFamily}
    (P : PhysicalCavitySections geo c) {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hw : ∀ t ≥ (2:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) y)
    (reg : d.ToroidalPowerRegularity) (hΩ : ∀ t ≥ (2:ℝ), ∀ y ∈ frontier d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    (W : UniformExpBoundFrom d.wInterior (closure d.conductor5) 2) :
    UniformExpBoundFrom (fun t j => (P.area j).normalFlux (d.sourceFlux t)) univ 2 := by
  apply P.cavity_shear_decay_of_flux _ P.totalWallBound_nonneg _
    hc (fun t ht y hy => (hw t ht y hy).of_le (by decide)) hΩ W
  intro t ht j f m hm hf point
  have ht₀ : 0 < t := by linarith
  have K := (P.domains.cavity j).2.1.isCompact_closure.of_isClosed_subset isClosed_frontier (frontier_subset_closure (s := c.crossSection j))
  have cont (p : E 2) (hp : p ∈ frontier (c.crossSection j)) : ContDiffAt ℝ 1 (d.sourceFlux t) p := by
    have loc := P.lifted_wall_point (d := d) j hp
    have hy := frontier_subset_closure loc.2
    apply (d.cavity_wall_fluxes_c1 loc.1.ne' (hw t ht _ hy) (reg.spatial t ht₀ _ hy) ?_).2
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact ((hc.eta_c2 t ht₀.le).1.of_le (by decide)).contDiffAt
    · exact ((hc.a_c2 t ht₀.le).1.of_le (by decide)).contDiffAt
    · exact ((hc.velocity_c2 t ht₀.le 4).1.of_le (by decide)).contDiffAt
    · exact hΩ t ht _ loc.2
  have hi := (P.area j).flux_integrable K (fun p hp => (cont p hp).continuousAt.continuousWithinAt)
  exact ((P.area j).flux_bound_modulo_gradient K hi hf point).trans (mul_le_mul_of_nonneg_left (P.coordinateBound_le_total j) hm)

end Cowling
