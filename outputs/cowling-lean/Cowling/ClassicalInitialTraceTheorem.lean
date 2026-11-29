module

public import Cowling.ClassicalInitialTrace
public import Cowling.ClassicalSlabRegularity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The initial magnetic field enters through its finite energy and its strong
right-hand energy trace. Classical derivatives, currents and Faraday identities
are used on positive time intervals and may be singular as time tends to zero. -/
theorem PhysicalData.classical_theorem_one_from_initial_trace (d : PhysicalData)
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
    (h₀ : d.HasFiniteMagneticEnergy 0) (htrace : ContinuousWithinAt d.magneticTrajectory (Ici 0) 0)
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hnear : ∀ s > (0:ℝ), ∀ b > s, ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Ioo s b, ∀ x : E 3, ‖x‖ ≤ R →
      ‖deriv (fun r => d.magneticField r x) t‖ ≤ C)
    (hfar : ∀ s > (0:ℝ), ∀ b > s, ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo s b, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun r => d.w r (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun r => d.w r y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4) :
    NoteTheorem1Target d ∧ UniformExpBoundFrom (fun t j => deriv (c.amplitude j) t) univ 2 := by
  let geo := geometry_of_smooth_conductor ho hb hconn rot wall liftWall
  obtain ⟨x,hx⟩ := geo.connected.nonempty
  have ell := hc.ellipticity 0 le_rfl _ (subset_closure ((d.mem_lift_conductor geo x).mpr hx))
  obtain ⟨α,L,hL,hadm⟩ := d.admissible_in_rotating_frame geo hs
    (hc.classical_energy_bounds (fun t ht y hy => hΩ t ht y (subset_closure hy))) meas
  let C := d.removeRigidRotation α
  have bounds := d.rigid_spatial_bounds α hc
  have symm := d.rigid_axisymmetry α hs
  have hmatch := fun t (ht : 0 < t) => P.matched_magnetic_field vac hm htr (hr t ht) reg
  have law' := P.remove_rigid_faraday law (fun t ht y hy => ((hr t ht).spatial y hy).of_le (by decide)) α
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun y hy =>
    (d.mem_lift_conductor geo y).mpr hy).closure (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  have restart (s : ℝ) (hs₀ : 0 < s) : ClassicalFaradayRealization (C.after s) := by
    obtain ⟨K,R,hK,H⟩ := hfield s hs₀
    apply C.faraday_restart_from_scalar_equations geo P symm hc.eta0_pos (ell.1.trans ell.2) hL hadm
      hi hm htr hdiv hv hp (d.rigid_toroidal_equation α hq) law' vac hmatch _
      (fun t ht y hy => d.poloidal_joint_off_wall geo hm (hr t ht) hy)
      (fun t ht => d.matched_potential_time_c1 geo hm htr (hr t ht)) hs₀
      (P.finite_energy_of_poloidal_falloff vac htr hs₀.le hK H) (hnear s hs₀) (hfar s hs₀)
      (fun _ _ => d.current_continuous_on_positive_slab geo hs hr reg hs₀)
    intro t ht y hy
    have hy' := lift hy
    refine ⟨((hr t ht).spatial _ hy').of_le (by decide),reg.spatial t ht _ hy',?_⟩
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact ((bounds.eta_c2 t ht.le).1.of_le (by decide)).contDiffAt
    · exact ((bounds.a_c2 t ht.le).1.of_le (by decide)).contDiffAt
    · exact ((bounds.velocity_c2 t ht.le 4).1.of_le (by decide)).contDiffAt
    · exact (hΩ t ht _ hy').sub (contDiffAt_const (c := α t))
  obtain ⟨energy,budget⟩ := C.energy_and_dissipation_from_restarts geo hc.eta0_pos (ell.1.trans ell.2) hL hadm
    symm hm htr hdiv hv hmatch (fun t ht y hy => ((hr t ht).spatial y hy).of_le (by decide))
    (fun t ht y hy => (reg.spatial t ht _ (subset_closure ((d.mem_lift_conductor geo y).mpr hy))).differentiableAt (by decide))
    h₀ htrace restart
  have current := d.poloidal_current_decay_from_dissipation geo budget hc hm htr hi hp he hr
  exact d.classical_decay_from_poloidal_current geo hs energy current hc hm htr hi he hr reg hq
    (fun t ht y hy => hΩ t (by linarith) y (frontier_subset_closure hy)) P vac law

end Cowling
