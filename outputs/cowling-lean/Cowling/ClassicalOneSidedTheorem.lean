module

public import Cowling.ClassicalConductorTheorem
public import Cowling.ClassicalVacuumFalloff

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- These are the one-sided poloidal derivatives used for the pointwise current
estimate. Spatial derivatives up to order four are local on the conductor side.
The vacuum patches and the transmission argument use a single time differentiation. -/
structure PhysicalData.PoloidalCurrentRegularity (d : PhysicalData) : Prop where
  spatial : ∀ t > (0:ℝ), ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 4 (d.wInterior t) x
  conductor : ∀ t > (0:ℝ), ∀ x ∈ closure d.conductor5, SpatialTimeThreeAt (fun p : ℝ × E 5 => d.wInterior p.1 p.2) (t,x)
  vacuum : ∀ t > (0:ℝ), ∀ x ∈ (closure d.conductor5)ᶜ, SpatialTimeThreeAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,x)
  wall : ∀ t > (0:ℝ), ∀ y : ↥(frontier d.conductor5), ∃ W : ℝ × E 5 → ℝ, SpatialTimeThreeAt W (t,(y:E 5)) ∧
    ∀ᶠ p in 𝓝 (t,(y:E 5)), p.2 ∈ (closure d.conductor5)ᶜ → W p = d.w p.1 p.2

/-- The physical exterior decay provides both limits at lifted infinity. Local
regularity at positive times gives the compact slabs used in the current iteration. -/
theorem PhysicalData.current_regularity_from_physical_falloff (d : PhysicalData) (hs : d.AxisymmetricData)
    {η₀ η₁ k : ℝ} (hc : ConductorSpatialBounds d η₀ η₁ k) (w : d.PoloidalCurrentRegularity)
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, ∀ x : E 3, R < ‖x‖ → |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3)
    (hfar : ∀ t > (0:ℝ), ∃ K R : ℝ, ∀ x : E 3, R < ‖x‖ → |deriv (fun s => d.w s (liftPhysical x)) t| ≤ K/(1+‖x‖)^3)
    {t : ℝ} (ht : 0 < t) : d.CurrentSliceRegularity t := by
  have wall : d.PoloidalWallSmoothness t := by
    refine ⟨fun y => w.conductor t ht y (frontier_subset_closure y.property),w.wall t ht,?_,?_,?_⟩
    · intro y
      exact ((hc.eta_c2 t ht.le y (frontier_subset_closure y.property)).1.of_le (by decide))
    · intro y
      exact ((hc.a_c2 t ht.le y (frontier_subset_closure y.property)).1.of_le (by decide))
    · intro y
      exact (contDiffAt_piLp 2).2 (fun i => (hc.velocity_c2 t ht.le y (frontier_subset_closure y.property) i).1.of_le (by decide))
  refine ⟨ht,wall,w.spatial t ht,⟨t/2,t+1,half_lt_self ht,by linarith,fun s hs x hx =>
    w.conductor s ((half_pos ht).trans_le hs.1) x hx⟩,w.vacuum t ht,?_,?_⟩
  · obtain ⟨K,R,h⟩ := hfield t ht
    exact axisymmetric_vacuum_limit (hs t ht.le).1 h
  · obtain ⟨K,R,h⟩ := hfar t ht
    exact axisymmetric_vacuum_limit (axisymmetric_time_derivative (fun s hs₀ => (hs s hs₀).1) ht) h

/-- The energy estimate uses the first-order coefficient bounds and the two signed
fluxes on every actual cavity. -/
theorem PhysicalData.classical_energy_from_one_sided_derivatives (d : PhysicalData)
    (ho : IsOpen d.conductor) (hb : Bornology.IsBounded d.conductor) (hconn : IsConnected d.conductor)
    (rot : ∀ θ x, rotate θ x ∈ d.conductor ↔ x ∈ d.conductor)
    (wall : SmoothBoundary d.conductor) (liftWall : SmoothBoundary d.conductor5)
    (C : ↥(toroidalCavities (geometry_of_smooth_conductor ho hb hconn rot wall liftWall)) → ℝ → ℝ)
    (hs : d.AxisymmetricData)
    {a M k : ℝ} (ha : 0 < a) (hM : a ≤ M) (hc : d.ClassicalEnergyCoefficientBounds a M k) (meas : d.MeasurableCoefficients)
    (coeff : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f y)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) (vac : d.ComponentVacuumToroidalValues (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) C)
    (law : d.ComponentFaradayEquation (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) C)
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
  exact d.classical_energy_on_actual_vacuum_components ho hb hconn rot wall liftWall C hs ha hM hc meas coeff hm htr hdiv hv hp hq
    (physicalCavityFamily.vacuum_values_of_components geo vac) (physicalCavityFamily.faraday_of_components geo law)
    w q h₀ initial hfield hfar

/-- The energy, full field, conductor current and circulation estimates follow from
the one-sided scalar equations and the local spatial and mixed derivatives. -/
theorem PhysicalData.classical_theorem_one_from_one_sided_derivatives (d : PhysicalData)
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
    (w : d.PoloidalCurrentRegularity) (reg : d.ToroidalPowerRegularity)
    (hΩ : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hfar : ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    NoteTheorem1Target d ∧ UniformExpBoundFrom (fun t V => deriv (C V) t) univ 2 := by
  apply d.classical_theorem_one_from_conductor_spatial_bounds ho hb hconn rot wall liftWall C hs meas hc hm htr hdiv hv hp he hq
    vac law _ reg hΩ h₀ initial hfield hfar
  intro t ht
  apply d.current_regularity_from_physical_falloff hs hc w _ _ ht
  · intro s hs₀
    obtain ⟨K,R,_,H⟩ := hfield s hs₀
    exact ⟨K,R,fun x hx => (H x hx).1⟩
  · intro s hs₀
    obtain ⟨K,R,_,H⟩ := hfar (s+1) (by linarith)
    exact ⟨K,R,fun x hx => (H s ⟨hs₀,by linarith⟩ x hx).1⟩

end Cowling
