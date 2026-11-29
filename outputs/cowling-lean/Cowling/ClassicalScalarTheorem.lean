module

public import Cowling.ClassicalPointwiseTheorem
public import Cowling.ClassicalScalarEnergy
public import Cowling.ClassicalEnergyRegularity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Joint regularity of the one-sided potentials gives the physical
space-time derivatives at every point away from the interfaces. -/
theorem PhysicalData.poloidal_joint_off_wall_of_energy_regularity (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) {t : ℝ} (hr : d.PoloidalEnergyRegularity t)
    {x : E 3} (hx : x ∉ frontier d.conductor) :
    SpatialTimeTwoAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x) := by
  by_cases hg : x ∈ d.conductor
  · have hy := (d.mem_lift_conductor geo x).mpr hg
    apply (hr.interior _ (subset_closure hy)).congr_of_eventuallyEq
    have N := (isOpen_Ioi.prod (d.lifted_conductor_open_bounded geo).1).mem_nhds
      (show (t,liftPhysical x) ∈ Ioi (0:ℝ) ×ˢ d.conductor5 from ⟨hr.positive,hy⟩)
    exact mem_of_superset N (fun p hp => (hm p.1 hp.1.le p.2 (subset_closure hp.2)).1.symm)
  · have hv : x ∉ closure d.conductor := fun hc => hx (geo.isOpen.frontier_eq.symm ▸ ⟨hc,hg⟩)
    exact hr.vacuum _ (physical_meridian_vacuum d x (meridional_point_in_vacuum d geo hv))

/-- The local current regularity supplies the one-sided energy regularity. -/
theorem PhysicalData.poloidal_joint_off_wall (d : PhysicalData) (geo : Geometry d.conductor)
    (hm : d.InteriorExtensionsAgree) {t : ℝ} (hr : d.CurrentSliceRegularity t)
    {x : E 3} (hx : x ∉ frontier d.conductor) :
    SpatialTimeTwoAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x) :=
  d.poloidal_joint_off_wall_of_energy_regularity geo hm hr.energy hx

/-- The scalar conductor and vacuum equations, magnetic transmission, and
the circulation equations of the actual cavities give exponential energy
decay from time zero. The full magnetic field, one-sided current and cavity
circulation rates decay pointwise from time two. The initial-trace and
compact-time regularity assumptions specify the classical data used here. -/
theorem PhysicalData.classical_theorem_one_from_scalar_equations (d : PhysicalData) (geo : Geometry d.conductor)
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hweak : Admissible d.conductor d.weakCoefficients a M L)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (he : d.VacuumHarmonicity) (hq : d.ToroidalEquation)
    (vac : c.VacuumToroidalValues d) (law : c.FaradayEquation d)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (reg : d.ToroidalPowerRegularity)
    (hΩ : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    (hmatch : ∀ t ≥ (0:ℝ), MatchedC1 d.conductor (d.magneticField t)) (h₀ : d.HasFiniteMagneticEnergy 0)
    (hini : ∀ᵐ x ∂volume, ContinuousWithinAt (fun t => d.magneticField t x) (Ici 0) 0)
    (hw : ∀ t > (0:ℝ), ContDiff ℝ 1 (fun y => deriv (fun s => d.w s y) t))
    (hnear : ∀ T > (0:ℝ), ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Ioo 0 T, ∀ x : E 3, ‖x‖ ≤ R →
      ‖deriv (fun s => d.magneticField s x) t‖ ≤ C)
    (hfar : ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun s => d.w s (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun s => d.w s y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hj : ∀ T > (0:ℝ), ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Icc 0 T ×ˢ closure d.conductor)) :
    NoteTheorem1Target d ∧ UniformExpBoundFrom (fun t j => deriv (c.amplitude j) t) univ 2 := by
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from
    fun x hx => (d.mem_lift_conductor geo x).mpr hx).closure
    (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  apply d.classical_theorem_one_from_faraday geo _ hs ha hM hL hweak hc hm htr hi hp he hr reg hq
    (fun t ht y hy => hΩ t (by linarith) y (frontier_subset_closure hy)) P vac law
  apply classical_realization_from_scalar_equations d geo c P.orientedMeridianVacuum ha hM hL hweak
    hs hi hm htr hdiv hv hp hq law vac hmatch h₀ hini _ (fun t ht _ hx =>
      d.poloidal_joint_off_wall geo hm (hr t ht) hx) hw hnear hfar hj
  intro t ht x hx
  have hy := lift hx
  refine ⟨((hr t ht).spatial _ hy).of_le (by decide),reg.spatial t ht _ hy,?_⟩
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ((hc.eta_c2 t ht.le).1.of_le (by decide)).contDiffAt
  · exact ((hc.a_c2 t ht.le).1.of_le (by decide)).contDiffAt
  · exact ((hc.velocity_c2 t ht.le 4).1.of_le (by decide)).contDiffAt
  · exact hΩ t ht _ hy

/-- Finite field and current norms on the first two time units extend the
pointwise estimate through the initial time with the same decay rate. -/
theorem StrongConclusion.from_initial_interval {d : PhysicalData} (h : StrongConclusion d)
    {K : ℝ} (hK : 0 ≤ K) (hshort : ∀ t ∈ Icc (0:ℝ) 2,
      (∀ x, ‖d.magneticField t x‖ ≤ K) ∧ (∀ x ∈ closure d.conductor, ‖d.conductorCurrent t x‖ ≤ K)) :
    ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ t ≥ (0:ℝ),
      (∀ x, ‖d.magneticField t x‖ ≤ C*Real.exp (-σ*t)) ∧
      (∀ x ∈ closure d.conductor, ‖d.conductorCurrent t x‖ ≤ C*Real.exp (-σ*t)) := by
  obtain ⟨A,σ,hA,hσ,H⟩ := h
  refine ⟨max A (K*Real.exp (σ*2)),σ,hA.trans (le_max_left ..),hσ,?_⟩
  intro t ht
  by_cases htwo : 2 ≤ t
  · have hbound := mul_le_mul_of_nonneg_right (le_max_left A (K*Real.exp (σ*2))) (Real.exp_pos (-σ*t)).le
    exact ⟨fun x => ((H t htwo).1 x).trans hbound,fun x hx => ((H t htwo).2 x hx).trans hbound⟩
  · have he : 1 ≤ Real.exp (σ*2 + -σ*t) := Real.one_le_exp (by nlinarith [lt_of_not_ge htwo])
    have hb : K ≤ max A (K*Real.exp (σ*2))*Real.exp (-σ*t) := calc
      K = K*1 := (mul_one K).symm
      _ ≤ K*Real.exp (σ*2 + -σ*t) := mul_le_mul_of_nonneg_left he hK
      _ = (K*Real.exp (σ*2))*Real.exp (-σ*t) := by rw [Real.exp_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le
    have H₀ := hshort t ⟨ht,(lt_of_not_ge htwo).le⟩
    exact ⟨fun x => (H₀.1 x).trans hb,fun x hx => (H₀.2 x hx).trans hb⟩

end Cowling
