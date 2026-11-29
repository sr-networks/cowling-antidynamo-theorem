module

public import Cowling.ClassicalComponentEquations
public import Cowling.ClassicalEnergyInitialData
public import Cowling.ClassicalPointwiseTheorem
public import Cowling.ClassicalSurfaceCurrent

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The finite-energy and pointwise conclusions hold on the actual vacuum
components of the smooth physical conductor. The signed circulation law uses the
outward wall measure for each component. Geometry supplies the positive capacities,
the finite indexing and the bounds used to absorb the circulation derivatives. -/
theorem PhysicalData.classical_theorem_one_on_actual_vacuum_components (d : PhysicalData)
    (ho : IsOpen d.conductor) (hb : Bornology.IsBounded d.conductor) (hconn : IsConnected d.conductor)
    (rot : ∀ θ x, rotate θ x ∈ d.conductor ↔ x ∈ d.conductor)
    (wall : SmoothBoundary d.conductor) (liftWall : SmoothBoundary d.conductor5)
    (C : ↥(toroidalCavities (geometry_of_smooth_conductor ho hb hconn rot wall liftWall)) → ℝ → ℝ) (hs : d.AxisymmetricData)
    (meas : d.MeasurableCoefficients)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (he : d.VacuumHarmonicity) (hq : d.ToroidalEquation)
    (vac : d.ComponentVacuumToroidalValues (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) C)
    (law : d.ComponentFaradayEquation (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) C)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (reg : d.ToroidalPowerRegularity)
    (hΩ : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hfar : ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    NoteTheorem1Target d ∧ UniformExpBoundFrom (fun t V => deriv (C V) t) univ 2 := by
  let geo := geometry_of_smooth_conductor ho hb hconn rot wall liftWall
  let P := physicalCavityFamily.sections geo C
  have values := physicalCavityFamily.vacuum_values_of_components geo vac
  have flux := physicalCavityFamily.faraday_of_components geo law
  obtain ⟨x,hx⟩ := geo.connected.nonempty
  have ell := hc.ellipticity 0 le_rfl _ (subset_closure ((d.mem_lift_conductor geo x).mpr hx))
  have coeff (t : ℝ) (ht : 0 < t) (y : E 5) (hy : y ∈ closure d.conductor5) (f : E 5 → ℝ)
      (hf : f ∈ [d.eta t,d.a t,d.vz t,d.omega t]) : ContDiffAt ℝ 1 f y := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact ((hc.eta_c2 t ht.le).1.of_le (by decide)).contDiffAt
    · exact ((hc.a_c2 t ht.le).1.of_le (by decide)).contDiffAt
    · exact ((hc.velocity_c2 t ht.le 4).1.of_le (by decide)).contDiffAt
    · exact hΩ t ht y hy
  have w := fun t ht => (hr t ht).energy
  have hi := d.interior_regular_of_energy_profiles w reg
  obtain ⟨energy,budget⟩ := d.classical_energy_from_surface_equations ho hb hconn rot wall liftWall P hs
    hc.eta0_pos (ell.1.trans ell.2) (hc.classical_energy_bounds (fun t ht y hy => hΩ t ht y (subset_closure hy))) meas coeff hm htr hdiv hv hp hq
    values flux w reg h₀ initial hfield hfar
  have z := d.poloidal_current_decay_from_dissipation geo budget hc hm htr hi hp he hr
  have strong := d.classical_decay_from_section_estimates geo hs energy z hc hm htr hi he hr reg hq P _
    values (P.rate_estimate_from_surface_equation flux hc reg)
    (P.surface_shear_decay hc (fun t ht y hy => (w t (by linarith)).spatial y hy) reg
      (fun t ht y hy => hΩ t (by linarith) y (frontier_subset_closure hy)))
  exact ⟨strong.1,physicalCavityFamily.component_rate_decay geo strong.2⟩

end Cowling
