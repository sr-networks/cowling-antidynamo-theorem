module

public import Cowling.ClassicalRotatingCoefficients
public import Cowling.ClassicalScalarTheorem

@[expose] public section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The scalar toroidal equation is invariant under rigid rotation. -/
theorem PhysicalData.rigid_toroidal_equation (d : PhysicalData) (α : ℝ → ℝ)
    (hq : d.ToroidalEquation) : (d.removeRigidRotation α).ToroidalEquation := by
  intro t ht x hx
  rw [d.rigid_interior_forcing α]
  exact hq t ht x hx

/-- The energy, field, current and individual circulation bounds follow
with bounded angular shear and measurable coefficients. Angular velocity
may contain any time-dependent uniform rotation. -/
theorem PhysicalData.classical_theorem_one_with_bounded_shear (d : PhysicalData) (geo : Geometry d.conductor)
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (hs : d.AxisymmetricData)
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
    (hw : ∀ t > (0:ℝ), ContDiff ℝ 1 (fun y => deriv (fun s => d.w s y) t))
    (hnear : ∀ T > (0:ℝ), ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Ioo 0 T, ∀ x : E 3, ‖x‖ ≤ R →
      ‖deriv (fun s => d.magneticField s x) t‖ ≤ C)
    (hfar : ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun s => d.w s (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun s => d.w s y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hj : ∀ T > (0:ℝ), ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Icc 0 T ×ˢ closure d.conductor)) :
    NoteTheorem1Target d ∧ UniformExpBoundFrom (fun t j => deriv (c.amplitude j) t) univ 2 := by
  obtain ⟨x,hx⟩ := geo.connected.nonempty
  have hx' := (d.mem_lift_conductor geo x).mpr hx
  have ell := hc.ellipticity 0 le_rfl _ (subset_closure hx')
  obtain ⟨α,L,hL,hadm⟩ := d.admissible_in_rotating_frame geo hs
    (hc.classical_energy_bounds (fun t ht x hx => hΩ t ht x (subset_closure hx))) meas
  let C := d.removeRigidRotation α
  have hcur (t : ℝ) (ht : 0 < t) : C.CurrentSliceRegularity t := by
    obtain ⟨a,b,c,e,f,g,i⟩ := hr t ht
    exact ⟨a,⟨b.interior,b.exterior,b.diffusivity,b.reaction,b.velocity⟩,c,e,f,g,i⟩
  have law' := P.remove_rigid_faraday law (fun t ht x hx => ((hr t ht).spatial x hx).of_le (by decide)) α
  exact C.classical_theorem_one_from_scalar_equations geo P (d.rigid_axisymmetry α hs)
    hc.eta0_pos (ell.1.trans ell.2) hL hadm (d.rigid_spatial_bounds α hc) hm htr hi hdiv hv
    hp he (d.rigid_toroidal_equation α hq) vac law' hcur ⟨reg.spatial,reg.joint⟩
    (fun t ht x hx => (hΩ t ht x hx).sub (contDiffAt_const (c := α t))) hmatch h₀ hini hw hnear hfar hj

/-- The energy conclusion uses bounded diffusivity, meridional coefficients
and angular shear together with the lower-order classical regularity of
the scalar Faraday construction. -/
theorem PhysicalData.classical_energy_with_bounded_shear (d : PhysicalData) (geo : Geometry d.conductor) {c : CavityFamily}
    (P : PhysicalCavityParametrization geo c)
    {a M k : ℝ} (ha : 0 < a) (hM : a ≤ M)
    (meas : d.MeasurableCoefficients) (bounds : d.ClassicalEnergyCoefficientBounds a M k)
    (hs : d.AxisymmetricData)
    (hr : d.InteriorClassicalRegularity) (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (hq : d.ToroidalEquation) (hlaw : c.FaradayEquation d) (hcav : c.VacuumToroidalValues d)
    (hmatch : ∀ t ≥ (0:ℝ), MatchedC1 d.conductor (d.magneticField t)) (h₀ : d.HasFiniteMagneticEnergy 0)
    (hini : ∀ᵐ x ∂volume, ContinuousWithinAt (fun t => d.magneticField t x) (Ici 0) 0)
    (hreg : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5,
      ContDiffAt ℝ 2 (d.wInterior t) y ∧ ContDiffAt ℝ 2 (d.qInterior t) y ∧
      ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f y)
    (hjoint : ∀ t > (0:ℝ), ∀ x ∉ frontier d.conductor, SpatialTimeTwoAt (fun p : ℝ × E 5 => d.w p.1 p.2) (t,liftPhysical x))
    (hw : ∀ t > (0:ℝ), ContDiff ℝ 1 (fun y => deriv (fun s => d.w s y) t))
    (hnear : ∀ T > (0:ℝ), ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Ioo 0 T, ∀ x : E 3, ‖x‖ ≤ R →
      ‖deriv (fun s => d.magneticField s x) t‖ ≤ C)
    (hfar : ∀ T > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo 0 T, ∀ x : E 3, R < ‖x‖ →
      |deriv (fun s => d.w s (liftPhysical x)) t| ≤ K/(1+‖x‖)^3 ∧
      ‖gradient (fun y => deriv (fun s => d.w s y) t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (hj : ∀ T > (0:ℝ), ContinuousOn (fun p : ℝ × E 3 => d.conductorCurrent p.1 p.2) (Icc 0 T ×ˢ closure d.conductor)) : EnergyConclusion d := by
  obtain ⟨α,L,hL,hadm⟩ := d.admissible_in_rotating_frame geo hs bounds meas
  let C := d.removeRigidRotation α
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun x hx =>
    (d.mem_lift_conductor geo x).mpr hx).closure (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  have law' := P.remove_rigid_faraday hlaw (fun t ht y hy => (hreg t ht y hy).1) α
  apply classical_energy_from_scalar_equations C geo c P.orientedMeridianVacuum ha hM hL hadm
    (d.rigid_axisymmetry α hs) hr hm htr hdiv hv hp (d.rigid_toroidal_equation α hq) law' hcav
    hmatch h₀ hini _ hjoint hw hnear hfar hj
  intro t ht x hx
  obtain ⟨a,b,H⟩ := hreg t ht _ (lift hx)
  refine ⟨a,b,?_⟩
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact H (d.eta t) (by simp)
  · exact H (d.a t) (by simp)
  · exact H (d.vz t) (by simp)
  · exact (H (d.omega t) (by simp)).sub (contDiffAt_const (c := α t))

end Cowling
