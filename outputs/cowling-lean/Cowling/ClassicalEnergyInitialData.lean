module

public import Cowling.ClassicalMagneticTime
public import Cowling.ClassicalPhysicalTrace

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The energy part of the classical theorem uses a positive bounded
diffusivity, bounded meridional coefficients and bounded angular shear.
Only first spatial coefficient derivatives enter the energy bounds. The
field starts from finite energy and ordinary joint right continuity. -/
theorem PhysicalData.classical_energy_from_surface_equations (d : PhysicalData)
    (ho : IsOpen d.conductor) (hb : Bornology.IsBounded d.conductor) (hconn : IsConnected d.conductor)
    (rot : ∀ θ x, rotate θ x ∈ d.conductor ↔ x ∈ d.conductor)
    (wall : SmoothBoundary d.conductor) (liftWall : SmoothBoundary d.conductor5)
    {c : CavityFamily} (P : PhysicalCavitySections (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) c) (hs : d.AxisymmetricData)
    {a M k : ℝ} (ha : 0 < a) (hM : a ≤ M) (hc : d.ClassicalEnergyCoefficientBounds a M k) (meas : d.MeasurableCoefficients)
    (coeff : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f y)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) (vac : c.VacuumToroidalValues d) (law : P.SurfaceFaradayEquation (d := d))
    (w : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (q : d.ToroidalPowerRegularity)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hfar : ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    EnergyConclusion d ∧ ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧ ∀ s ≥ (0:ℝ),
      (∫ t in Ioc s (s+1), d.poloidalDissipation5 t) ≤ P*Real.exp (-γ*s)*d.magneticEnergy 0 := by
  let geo := geometry_of_smooth_conductor ho hb hconn rot wall liftWall
  have cont := P.initial_continuity_of_energy_regularity vac hm htr w q initial
  obtain ⟨K,R,hK,H⟩ := hfar 1 (by norm_num)
  have trace := P.initial_trace_of_energy_regularity vac hm htr w h₀ cont hK H
  apply d.energy_and_dissipation_from_surface_trace geo P hs ha hM hc meas coeff hm htr hdiv hv hp hq vac law w q h₀ trace hfield
    (fun s hs b _ R => P.magnetic_time_bound_of_energy_regularity vac hm htr w q (b := b) hs R)
  intro s hs b hb
  obtain ⟨K,R,hK,H⟩ := hfar b (hs.trans hb)
  exact ⟨K,R,hK,fun t ht => H t ⟨hs.trans ht.1,ht.2⟩⟩

/-- Every actual toroidal vacuum component enters the energy estimate through its own
normal flux equation, with its finite indexing, positive capacity and wall measure constructed from geometry. -/
theorem PhysicalData.classical_energy_on_actual_vacuum_components (d : PhysicalData)
    (ho : IsOpen d.conductor) (hb : Bornology.IsBounded d.conductor) (hconn : IsConnected d.conductor)
    (rot : ∀ θ x, rotate θ x ∈ d.conductor ↔ x ∈ d.conductor)
    (wall : SmoothBoundary d.conductor) (liftWall : SmoothBoundary d.conductor5)
    (C : ↥(toroidalCavities (geometry_of_smooth_conductor ho hb hconn rot wall liftWall)) → ℝ → ℝ)
    (hs : d.AxisymmetricData)
    {a M k : ℝ} (ha : 0 < a) (hM : a ≤ M) (hc : d.ClassicalEnergyCoefficientBounds a M k) (meas : d.MeasurableCoefficients)
    (coeff : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f y)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) (vac : (physicalCavityFamily (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) C).VacuumToroidalValues d)
    (law : (physicalCavityFamily.sections (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) C).SurfaceFaradayEquation (d := d))
    (w : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (q : d.ToroidalPowerRegularity)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hfar : ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    EnergyConclusion d ∧ ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧ ∀ s ≥ (0:ℝ),
      (∫ t in Ioc s (s+1), d.poloidalDissipation5 t) ≤ P*Real.exp (-γ*s)*d.magneticEnergy 0 :=
  d.classical_energy_from_surface_equations ho hb hconn rot wall liftWall (physicalCavityFamily.sections _ C) hs
    ha hM hc meas coeff hm htr hdiv hv hp hq vac law w q h₀ initial hfield hfar

/-- Oriented curves give the same physical energy estimate. -/
theorem PhysicalData.classical_energy_from_physical_initial_data (d : PhysicalData)
    (ho : IsOpen d.conductor) (hb : Bornology.IsBounded d.conductor) (hconn : IsConnected d.conductor)
    (rot : ∀ θ x, rotate θ x ∈ d.conductor ↔ x ∈ d.conductor)
    (wall : SmoothBoundary d.conductor) (liftWall : SmoothBoundary d.conductor5)
    {c : CavityFamily} (P : PhysicalCavityParametrization (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) c) (hs : d.AxisymmetricData)
    {a M k : ℝ} (ha : 0 < a) (hM : a ≤ M) (hc : d.ClassicalEnergyCoefficientBounds a M k) (meas : d.MeasurableCoefficients)
    (coeff : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f y)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) (vac : c.VacuumToroidalValues d) (law : c.FaradayEquation d)
    (w : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (q : d.ToroidalPowerRegularity)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hfar : ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    EnergyConclusion d ∧ ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧ ∀ s ≥ (0:ℝ),
      (∫ t in Ioc s (s+1), d.poloidalDissipation5 t) ≤ P*Real.exp (-γ*s)*d.magneticEnergy 0 :=
  d.classical_energy_from_surface_equations ho hb hconn rot wall liftWall P.sections hs ha hM hc meas coeff hm htr hdiv hv hp hq vac
    ((P.surface_faraday_iff vac hm htr q (fun t ht => (w t ht).spatial) coeff).mpr law) w q h₀ initial hfield hfar

end Cowling
