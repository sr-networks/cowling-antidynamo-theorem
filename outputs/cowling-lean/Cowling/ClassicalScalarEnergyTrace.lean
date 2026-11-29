module

public import Cowling.ClassicalInitialTrace
public import Cowling.ClassicalSlabRegularity
public import Cowling.ClassicalSurfacePeriods

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The one-sided scalar regularity used by the energy theorem supplies
the spatial and temporal derivatives in the conductor equations. -/
theorem PhysicalData.interior_regular_of_parabolic_profiles (d : PhysicalData)
    (w : ∀ t > (0:ℝ), d.PoloidalParabolicRegularity t) (q : d.ToroidalPowerRegularity) :
    d.InteriorClassicalRegularity := by
  intro t ht
  have cut (x : E 5) : ContDiffAt ℝ 1 (fun s : ℝ => (s,x)) t := contDiffAt_id.prodMk contDiffAt_const
  refine ⟨fun x hx => ((w t ht).spatial x (subset_closure hx)).contDiffWithinAt,
    fun x hx => (q.spatial t ht x (subset_closure hx)).contDiffWithinAt,?_,?_⟩
  · intro x hx
    exact (((w t ht).interior x (subset_closure hx)).joint.differentiableAt_one).comp (f := fun s => (s,x)) t
      (cut x).differentiableAt_one
  · intro x hx
    exact ((q.joint t ht x (subset_closure hx)).differentiableAt_one).comp (f := fun s => (s,x)) t (cut x).differentiableAt_one

theorem PhysicalData.interior_regular_of_energy_profiles (d : PhysicalData)
    (w : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (q : d.ToroidalPowerRegularity) :
    d.InteriorClassicalRegularity :=
  d.interior_regular_of_parabolic_profiles (fun t ht => (w t ht).parabolic) q

/-- Magnetic energy and the sliding dissipation integral follow from the
physical scalar equations with first-order coefficient bounds and a finite
initial energy trace. The one-sided conductor and vacuum profiles need two
local joint derivatives of the poloidal potential. -/
theorem PhysicalData.energy_and_dissipation_from_surface_trace (d : PhysicalData) (geo : Geometry d.conductor)
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (hs : d.AxisymmetricData)
    {a M k : ℝ} (ha : 0 < a) (hM : a ≤ M) (hc : d.ClassicalEnergyCoefficientBounds a M k) (meas : d.MeasurableCoefficients)
    (coeff : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f y)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) (vac : c.VacuumToroidalValues d) (law : P.SurfaceFaradayEquation (d := d))
    (w : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (q : d.ToroidalPowerRegularity)
    (h₀ : d.HasFiniteMagneticEnergy 0) (htrace : ContinuousWithinAt d.magneticTrajectory (Ici 0) 0)
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hnear : ∀ s > (0:ℝ), ∀ b > s, ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Ioo s b, ∀ x : E 3, ‖x‖ ≤ R →
      ‖deriv (fun r => d.magneticField r x) t‖ ≤ C)
    (hfar : ∀ s > (0:ℝ), ∀ b > s, ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo s b, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    EnergyConclusion d ∧ ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧ ∀ s ≥ (0:ℝ),
      (∫ t in Ioc s (s+1), d.poloidalDissipation5 t) ≤ P*Real.exp (-γ*s)*d.magneticEnergy 0 := by
  obtain ⟨α,L,hL,hadm⟩ := d.admissible_in_rotating_frame geo hs hc meas
  let C := d.removeRigidRotation α
  have symm := d.rigid_axisymmetry α hs
  have hmatch := fun t (ht : 0 < t) => P.matched_magnetic_field_of_energy_regularity vac hm htr (w t ht) q
  have periods (t : ℝ) (ht : 0 < t) := P.rotating_faraday_periods law α ht (hs t ht.le).2.2.1
    (fun j => (P.amplitude_time_c1 vac htr hm q j ht).differentiableAt_one) (w t ht).spatial (q.spatial t ht) (coeff t ht)
  have hi := d.interior_regular_of_energy_profiles w q
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun y hy =>
    (d.mem_lift_conductor geo y).mpr hy).closure (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  have restart (s : ℝ) (hs₀ : 0 < s) : ClassicalFaradayRealization (C.after s) := by
    obtain ⟨K,R,hK,H⟩ := hfield s hs₀
    apply C.faraday_restart_from_periods geo P symm ha hM hL hadm
      hi hm htr hdiv hv hp (d.rigid_toroidal_equation α hq) periods vac hmatch _
      (fun t ht y hy => d.poloidal_joint_off_wall_of_energy_regularity geo hm (w t ht) hy)
      (fun t ht => d.matched_time_derivative_of_energy_regularity geo hm htr (w t ht)) hs₀
      (P.finite_energy_of_poloidal_falloff vac htr hs₀.le hK H) (hnear s hs₀) (hfar s hs₀)
      (fun _ _ => d.current_continuous_of_energy_regularity geo hs w q hs₀)
    intro t ht x hx
    have hy := lift hx
    refine ⟨(w t ht).spatial _ hy,q.spatial t ht _ hy,?_⟩
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact coeff t ht _ hy (d.eta t) (by simp)
    · exact coeff t ht _ hy (d.a t) (by simp)
    · exact coeff t ht _ hy (d.vz t) (by simp)
    · exact (coeff t ht _ hy (d.omega t) (by simp)).sub (contDiffAt_const (c := α t))
  exact C.energy_and_dissipation_from_restarts geo ha hM hL hadm symm hm htr hdiv hv hmatch
    (fun t ht => (w t ht).spatial) (fun t ht x hx => (q.spatial t ht _ (subset_closure ((d.mem_lift_conductor geo x).mpr hx))).differentiableAt (by decide))
    h₀ htrace restart

/-- The signed curve law gives the intrinsic surface equation for each regular cavity. -/
theorem PhysicalData.energy_and_dissipation_from_scalar_trace (d : PhysicalData) (geo : Geometry d.conductor)
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (hs : d.AxisymmetricData)
    {a M k : ℝ} (ha : 0 < a) (hM : a ≤ M) (hc : d.ClassicalEnergyCoefficientBounds a M k) (meas : d.MeasurableCoefficients)
    (coeff : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f y)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) (vac : c.VacuumToroidalValues d) (law : c.FaradayEquation d)
    (w : ∀ t > (0:ℝ), d.PoloidalEnergyRegularity t) (q : d.ToroidalPowerRegularity)
    (h₀ : d.HasFiniteMagneticEnergy 0) (htrace : ContinuousWithinAt d.magneticTrajectory (Ici 0) 0)
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hnear : ∀ s > (0:ℝ), ∀ b > s, ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Ioo s b, ∀ x : E 3, ‖x‖ ≤ R →
      ‖deriv (fun r => d.magneticField r x) t‖ ≤ C)
    (hfar : ∀ s > (0:ℝ), ∀ b > s, ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo s b, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    EnergyConclusion d ∧ ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧ ∀ s ≥ (0:ℝ),
      (∫ t in Ioc s (s+1), d.poloidalDissipation5 t) ≤ P*Real.exp (-γ*s)*d.magneticEnergy 0 :=
  d.energy_and_dissipation_from_surface_trace geo P.sections hs ha hM hc meas coeff hm htr hdiv hv hp hq vac
    ((P.surface_faraday_iff vac hm htr q (fun t ht => (w t ht).spatial) coeff).mpr law)
    w q h₀ htrace hfield hnear hfar

end Cowling
