module

public import Cowling.ClassicalShearTheorem
public import Cowling.ClassicalSmoothGeometry
public import Cowling.ClassicalTimeTransmission

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- On a bounded connected smooth axisymmetric conductor with smooth lift,
the physical scalar and cavity equations give full energy and pointwise decay
under the stated classical regularity. The geometry and the differentiated
matching conditions supply the vacuum structure and the global spatial
regularity of the time derivative. -/
theorem PhysicalData.classical_theorem_one_on_smooth_conductor (d : PhysicalData)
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
    (hmatch : ∀ t ≥ (0:ℝ), MatchedC1 d.conductor (d.magneticField t)) (h₀ : d.HasFiniteMagneticEnergy 0)
    (hini : ∀ᵐ x ∂volume, ContinuousWithinAt (fun t => d.magneticField t x) (Ici 0) 0)
    (hnear : ∀ T > (0:ℝ), ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Ioo 0 T, ∀ x : E 3, ‖x‖ ≤ R →
      ‖deriv (fun s => d.magneticField s x) t‖ ≤ C)
    (hfar : ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun s => d.w s (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun s => d.w s y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hj : ∀ T > (0:ℝ), ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Icc 0 T ×ˢ closure d.conductor)) :
    NoteTheorem1Target d ∧ UniformExpBoundFrom (fun t j => deriv (c.amplitude j) t) univ 2 := by
  let geo := geometry_of_smooth_conductor ho hb hconn rot wall liftWall
  exact d.classical_theorem_one_with_bounded_shear geo P hs meas hc hm htr hi hdiv hv hp he hq vac law
    hr reg hΩ hmatch h₀ hini (fun t ht => d.matched_potential_time_c1 geo hm htr (hr t ht)) hnear hfar hj

end Cowling
