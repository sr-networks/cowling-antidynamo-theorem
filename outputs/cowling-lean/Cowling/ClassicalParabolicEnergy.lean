module

public import Cowling.ClassicalOneSidedTheorem
public import Cowling.ClassicalParabolicContinuity
public import Cowling.ClassicalParabolicFaraday

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The energy conclusion of Theorem 1 follows directly from classical parabolic
regularity. The proof differentiates the poloidal flux only once in time and
uses the weak Faraday formulation to include both surface fluxes of every cavity. -/
theorem PhysicalData.classical_energy_from_parabolic_equations (d : PhysicalData)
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
    (w : ∀ t > (0:ℝ), d.PoloidalParabolicRegularity t) (q : d.ToroidalPowerRegularity)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (time : d.ExteriorTimeFalloff) :
    EnergyConclusion d ∧ ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧ ∀ s ≥ (0:ℝ),
      (∫ t in Ioc s (s+1), d.poloidalDissipation5 t) ≤ P*Real.exp (-γ*s)*d.magneticEnergy 0 := by
  let geo := geometry_of_smooth_conductor ho hb hconn rot wall liftWall
  let P := physicalCavityFamily.sections geo C
  have values := physicalCavityFamily.vacuum_values_of_components geo vac
  have flux := physicalCavityFamily.faraday_of_components geo law
  obtain ⟨α,L,hL,hadm⟩ := d.admissible_in_rotating_frame geo hs hc meas
  let D := d.removeRigidRotation α
  have symm := d.rigid_axisymmetry α hs
  have hmatch := fun t (ht : 0 < t) => P.matched_magnetic_field_of_parabolic_regularity values hm htr (w t ht) q
  have periods (t : ℝ) (ht : 0 < t) := P.rotating_faraday_periods flux α ht (hs t ht.le).2.2.1
    (fun j => (P.amplitude_time_c1 values htr hm q j ht).differentiableAt_one) (w t ht).spatial (q.spatial t ht) (coeff t ht)
  obtain ⟨bc,rep⟩ := P.parabolic_magnetic_trajectory values hm htr w q h₀ initial hfield time
  have wd (t : ℝ) (ht : 0 < t) : D.PoloidalParabolicRegularity t :=
    ⟨ht,(w t ht).interior,(w t ht).laplacian,(w t ht).vacuum,(w t ht).exterior⟩
  have qd : D.ToroidalPowerRegularity := ⟨q.spatial,q.joint⟩
  have restart (s : ℝ) (hs₀ : 0 < s) : ClassicalFaradayRealization (D.after s) := by
    apply D.faraday_restart_from_scalar_pairings geo ha hM hL hadm symm hm htr hdiv hv hmatch bc rep
      (fun t ht _ => d.current_continuous_of_parabolic_regularity geo hs w q ht) _ hs₀
    intro t ht F K graph
    apply P.magnetic_pairing_from_scalar_equations (d := D) symm hm htr hp (d.rigid_toroidal_equation α hq) values
      wd qd hfield ht (periods t ht) _ graph
    intro y hy f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact coeff t ht _ hy (d.eta t) (by simp)
    · exact coeff t ht _ hy (d.a t) (by simp)
    · exact coeff t ht _ hy (d.vz t) (by simp)
    · exact (coeff t ht _ hy (d.omega t) (by simp)).sub (contDiffAt_const (c := α t))
  exact D.energy_and_dissipation_from_restarts geo ha hM hL hadm symm hm htr hdiv hv hmatch
    (fun t ht => (w t ht).spatial) (fun t ht x hx => (q.spatial t ht _ (subset_closure ((d.mem_lift_conductor geo x).mpr hx))).differentiableAt (by decide))
    h₀ (bc 0 le_rfl) restart

end Cowling
