module

public import Cowling.ClassicalCavityArea

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology Classical
namespace Cowling
open Weak

/-- In every enclosed off-axis vacuum component, the toroidal potential
has its physical circulation value. The other vacuum components have zero toroidal field. -/
def PhysicalData.ComponentVacuumToroidalValues (d : PhysicalData) (geo : Geometry d.conductor)
    (C : ↥(toroidalCavities geo) → ℝ → ℝ) : Prop :=
  ∀ t ≥ (0:ℝ), ∀ x ∉ closure d.conductor5,
    (∀ V : ↥(toroidalCavities geo), meridian5 x ∈ positiveVacuumSection V.val → d.q t x = C V t / rhoSquared5 x) ∧
    ((∀ V : ↥(toroidalCavities geo), meridian5 x ∉ positiveVacuumSection V.val) → d.q t x = 0)

/-- In each actual cavity, the reciprocal-radius integral times the circulation
derivative equals the two signed meridional surface fluxes through its own boundary. -/
def PhysicalData.ComponentFaradayEquation (d : PhysicalData) (geo : Geometry d.conductor)
    (C : ↥(toroidalCavities geo) → ℝ → ℝ) : Prop :=
  ∀ V : ↥(toroidalCavities geo), ∀ t > (0:ℝ),
    (∫ x in positiveVacuumSection V.val, (x 0)⁻¹) * deriv (C V) t =
      (physicalCavityArea geo V).normalFlux (d.toroidalFlux t) + (physicalCavityArea geo V).normalFlux (d.sourceFlux t)

theorem physicalCavityFamily.vacuum_values_of_components {d : PhysicalData} (geo : Geometry d.conductor)
    {C : ↥(toroidalCavities geo) → ℝ → ℝ} (vac : d.ComponentVacuumToroidalValues geo C) :
    (physicalCavityFamily geo C).VacuumToroidalValues d := by
  intro t ht x hx
  obtain ⟨val,zero⟩ := vac t ht x hx
  refine ⟨fun j => val ((toroidalCavities geo).equivFin.symm j),?_⟩
  intro outside
  apply zero
  intro V
  simpa only [physicalCavityFamily,Equiv.symm_apply_apply] using outside ((toroidalCavities geo).equivFin V)

theorem physicalCavityFamily.faraday_of_components {d : PhysicalData} (geo : Geometry d.conductor)
    {C : ↥(toroidalCavities geo) → ℝ → ℝ} (law : d.ComponentFaradayEquation geo C) :
    (physicalCavityFamily.sections geo C).SurfaceFaradayEquation (d := d) := by
  intro j t ht
  exact law ((toroidalCavities geo).equivFin.symm j) t ht

theorem physicalCavityFamily.component_rate_decay {G : Set (E 3)} (geo : Geometry G)
    {C : ↥(toroidalCavities geo) → ℝ → ℝ}
    (bound : UniformExpBoundFrom (fun t j => deriv ((physicalCavityFamily geo C).amplitude j) t) univ 2) :
    UniformExpBoundFrom (fun t V => deriv (C V) t) univ 2 := by
  obtain ⟨A,σ,hA,hσ,H⟩ := bound
  refine ⟨A,σ,hA,hσ,?_⟩
  intro t ht V _
  simpa only [physicalCavityFamily,Equiv.symm_apply_apply] using H t ht ((toroidalCavities geo).equivFin V) (mem_univ _)

end Cowling
