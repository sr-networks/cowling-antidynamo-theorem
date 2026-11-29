module

public import Cowling.ClassicalToroidalGradientDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- For a classical Faraday realization with the stated local regularity,
the total energy decays from time zero,
and the full magnetic field and conductor current decay pointwise from
time two. The closed conductor includes the one-sided current on every
interface. The physical law also controls each cavity circulation rate. -/
theorem PhysicalData.classical_decay_from_section_estimates (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (energy : EnergyConclusion d)
    (z : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t)
    (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (g : ℝ → Fin c.count → ℝ) (vac : c.VacuumToroidalValues d)
    (odeBound : d.CavityRateEstimate c g) (shear : UniformExpBoundFrom d.wInterior (closure d.conductor5) 2 → UniformExpBoundFrom g univ 2) :
    NoteTheorem1Target d ∧ UniformExpBoundFrom (fun t j => deriv (c.amplitude j) t) univ 2 := by
  obtain ⟨q,data⟩ := P.toroidal_data_from_poloidal_current g vac htr hm hs hc reg eq hi hv hr shear energy z
  have grad := P.toroidal_gradient_decay g vac odeBound htr hm hc reg eq data
  have node := (P.toroidal_wall_and_circulation_decay g vac odeBound htr hm hc reg eq data).2
  have physical := d.magnetic_field_decay_from_section_data geo hs energy z hc hm htr hi hv hr reg eq P vac
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun x hx => (d.mem_lift_conductor geo x).mpr hx).closure
    (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  have current := d.current_decay_from_toroidal_gradient geo lift Subset.rfl hs hr reg physical.2 q grad
  exact ⟨⟨energy,strong_conclusion_of_uniform_estimates physical.1 current⟩,node⟩

/-- The physical curve law supplies both cavity estimates for the classical pointwise theorem. -/
theorem PhysicalData.classical_decay_from_poloidal_current (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (energy : EnergyConclusion d)
    (z : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t)
    (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    (hΩ : ∀ t ≥ (2:ℝ), ∀ y ∈ frontier d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d) (law : c.FaradayEquation d) :
    NoteTheorem1Target d ∧ UniformExpBoundFrom (fun t j => deriv (c.amplitude j) t) univ 2 :=
  d.classical_decay_from_section_estimates geo hs energy z hc hm htr hi hv hr reg eq P.sections
    (fun t j => c.boundaryFlux j (d.sourceFlux t)) vac (P.cavity_derivative_wall_bound law hc reg)
    (P.cavity_shear_decay law hc (fun t ht y hy => ((hr t (by linarith)).spatial y hy).of_le (by decide)) hΩ)

/-- The physical global Faraday realization supplies the energy and current estimates for the classical conclusion. -/
theorem PhysicalData.classical_theorem_one_from_faraday (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hweak : Admissible d.conductor d.weakCoefficients a M L)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t)
    (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    (hΩ : ∀ t ≥ (2:ℝ), ∀ y ∈ frontier d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d) (law : c.FaradayEquation d) :
    NoteTheorem1Target d ∧ UniformExpBoundFrom (fun t j => deriv (c.amplitude j) t) univ 2 := by
  have energy := realization.energy geo ha hM hL hweak
  have z := d.poloidal_current_pointwise_decay_from_equations geo realization hs ha hM hL hweak hc hm htr hi he hv hr
  exact d.classical_decay_from_poloidal_current geo hs energy z hc hm htr hi hv hr reg eq hΩ P vac law

set_option linter.unusedVariables false in
/-- The earlier formulation also allows callers to supply classical harmonic wall profiles. -/
theorem PhysicalData.classical_theorem_one_of_slice_profiles (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hweak : Admissible d.conductor d.weakCoefficients a M L)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (hprof : ∀ t > (0:ℝ), d.CurrentDirichletProfiles t) :
    type_of% (@PhysicalData.classical_theorem_one_from_faraday d geo realization hs a M L ha hM hL hweak η₀ η₁ k hc hm htr hi he hv hr) :=
  @PhysicalData.classical_theorem_one_from_faraday d geo realization hs a M L ha hM hL hweak η₀ η₁ k hc hm htr hi he hv hr

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.classical_theorem_one_of_dirichlet_profiles (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hweak : Admissible d.conductor d.weakCoefficients a M L)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.classical_theorem_one_of_slice_profiles d geo realization hs a M L ha hM hL hweak) :=
  @PhysicalData.classical_theorem_one_of_slice_profiles d geo realization hs a M L ha hM hL hweak

end Cowling
