module

public import Cowling.ClassicalCoefficientEquations

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The strong classical estimate uses spatial smoothness and coefficient bounds
on the closed conductor. Their axisymmetric global representatives are constructed
inside the proof and preserve the scalar equations and every signed cavity flux. -/
theorem PhysicalData.classical_theorem_one_from_conductor_spatial_bounds (d : PhysicalData)
    (ho : IsOpen d.conductor) (hb : Bornology.IsBounded d.conductor) (hconn : IsConnected d.conductor)
    (rot : ∀ θ x, rotate θ x ∈ d.conductor ↔ x ∈ d.conductor)
    (wall : SmoothBoundary d.conductor) (liftWall : SmoothBoundary d.conductor5)
    (C : ↥(toroidalCavities (geometry_of_smooth_conductor ho hb hconn rot wall liftWall)) → ℝ → ℝ) (hs : d.AxisymmetricData)
    (meas : d.MeasurableCoefficients)
    {η₀ η₁ k : ℝ} (hc : ConductorSpatialBounds d η₀ η₁ k)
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
  obtain ⟨S⟩ := hc.extension geo hs
  exact S.data.classical_theorem_one_on_actual_vacuum_components ho hb hconn rot wall liftWall C
    (S.axisymmetric hs) (S.measurable geo meas) (S.uniform_bounds hc) hm htr hdiv hv
    (S.poloidal_equation hp) he (S.toroidal_equation hq) vac (S.component_faraday geo law)
    (fun t ht => S.current_regularity (hr t ht)) ⟨reg.spatial,reg.joint⟩ hΩ h₀ initial hfield hfar

end Cowling
