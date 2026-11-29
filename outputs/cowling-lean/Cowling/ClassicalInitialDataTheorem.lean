module

public import Cowling.ClassicalMagneticTime
public import Cowling.ClassicalPhysicalTrace

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Classical continuity at the initial time and the specified exterior
falloff imply the energy and pointwise estimates on a smooth conductor.
The one-sided matching, compact bounds on positive-time derivatives and
strong initial energy trace all follow from the physical scalar data. -/
theorem PhysicalData.classical_theorem_one_from_physical_initial_data (d : PhysicalData)
    (ho : IsOpen d.conductor) (hb : Bornology.IsBounded d.conductor) (hconn : IsConnected d.conductor)
    (rot : ∀ θ x, rotate θ x ∈ d.conductor ↔ x ∈ d.conductor)
    (wall : SmoothBoundary d.conductor) (liftWall : SmoothBoundary d.conductor5)
    {c : CavityFamily} (P : PhysicalCavityParametrization (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) c) (hs : d.AxisymmetricData)
    (meas : d.MeasurableCoefficients)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (he : d.VacuumHarmonicity) (hq : d.ToroidalEquation)
    (vac : c.VacuumToroidalValues d) (law : c.FaradayEquation d)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (reg : d.ToroidalPowerRegularity)
    (hΩ : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hfar : ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    NoteTheorem1Target d ∧ UniformExpBoundFrom (fun t j => deriv (c.amplitude j) t) univ 2 := by
  have cont := P.field_continuous_on_initial_slab vac hm htr hr reg initial
  obtain ⟨K,R,hK,H⟩ := hfar 1 (by norm_num)
  have trace := P.initial_energy_trace vac hm htr hr h₀ cont hK H
  apply d.classical_theorem_one_from_initial_trace ho hb hconn rot wall liftWall P hs meas hc hm htr hi hdiv hv hp he hq vac law
    hr reg hΩ h₀ trace hfield (fun s hs b _ R => P.magnetic_time_bound vac hm htr hr reg (b := b) hs R)
  intro s hs b hb
  obtain ⟨K,R,hK,H⟩ := hfar b (hs.trans hb)
  exact ⟨K,R,hK,fun t ht => H t ⟨hs.trans ht.1,ht.2⟩⟩

end Cowling
