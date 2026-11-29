module

public import Cowling.ClassicalPoloidalMoserStep

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The unit-window dissipation bounds start the iteration at exponent two
and give pointwise exponential decay of the conductor current scalar. -/
theorem PhysicalData.current_decay_from_moser_steps (d : PhysicalData) (geo : Geometry d.conductor)
    (budget : ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧ ∀ s ≥ (0:ℝ),
      (∫ t in Ioc s (s+1), d.poloidalDissipation5 t) ≤ P*Real.exp (-γ*s)*d.magneticEnergy 0)
    (reg : ∀ t > (0:ℝ), d.InteriorCurrentSlice t) {C : ℝ} (hC : 0 < C) (steps : ∀ t > (1:ℝ), ∀ ε > (0:ℝ), MoserStepOn d.conductor5 t C
      (fun q => moserMagnitude ε (laplacian (d.wInterior q.1) q.2))) :
    UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2 := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨P,γ,hP,hγ,hwin⟩ := budget
  have h₀ : 0 ≤ d.magneticEnergy 0 := integral_nonneg (fun _ => sq_nonneg _)
  let Z (q : ℝ × E 5) := laplacian (d.wInterior q.1) q.2
  have regular (t : ℝ) (ht : 2 ≤ t) : ContinuousOn Z (Icc (t-1) t ×ˢ closure d.conductor5) := by
    intro q hq
    exact ((reg q.1 (by linarith only [ht,hq.1.1])).laplacian_c1 hq.2).continuousAt.continuousWithinAt
  obtain ⟨K,hK,bound⟩ := exponential_of_moser_windows_from ho hb (by norm_num : (1:ℝ) ≤ 2) hC
    (A := P*d.magneticEnergy 0) (mul_nonneg hP.le h₀) regular (fun t ht => steps t (by linarith))
    (fun s hs₀ => (hwin s hs₀).trans_eq (by ring))
  exact ⟨K,γ/2,hK,half_pos hγ,bound⟩

/-- Pointwise exponential decay of the lifted current follows from the
classical Faraday trajectory, the conductor equation and all wall fluxes. The
initial energy supplies the base of the iteration, and the variational
normal flux controls its nonlinear wall terms. -/
theorem PhysicalData.poloidal_current_decay_from_dissipation (d : PhysicalData) (geo : Geometry d.conductor)
    (budget : ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧ ∀ s ≥ (0:ℝ),
      (∫ t in Ioc s (s+1), d.poloidalDissipation5 t) ≤ P*Real.exp (-γ*s)*d.magneticEnergy 0)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) :
    UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2 := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨A⟩ := smooth_conductor_gauss_green ho geo.liftedBoundary hb
  obtain ⟨C,hC,steps⟩ := d.poloidal_current_moser_steps_from_equations geo A hc hm htr hi he hv hr
  exact d.current_decay_from_moser_steps geo budget (fun t ht => (hr t ht).interiorSlice) hC steps

/-- The global Faraday solution supplies the sliding dissipation estimate. -/
theorem PhysicalData.poloidal_current_pointwise_decay_from_equations (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hweak : Admissible d.conductor d.weakCoefficients a M L)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) :
    UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2 := by
  have ho := (d.lifted_conductor_open_bounded geo).1
  have hmap : MapsTo liftPhysical d.conductor d.conductor5 := fun x hx => (d.mem_lift_conductor geo x).mpr hx
  have hclosure := hmap.closure (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  apply d.poloidal_current_decay_from_dissipation geo _ hc hm htr hi he hv hr
  exact realization.lifted_current_decay geo ha hM hL hweak hs
    (fun t ht x hx => ((hr t ht).spatial _ (hclosure hx)).of_le (by decide))
    (fun t ht x hx => ((hi t ht).2.1.contDiffAt (ho.mem_nhds (hmap hx))).differentiableAt (by decide))

set_option linter.unusedVariables false in
/-- The earlier formulation also allows callers to supply classical harmonic wall profiles. -/
theorem PhysicalData.poloidal_current_pointwise_decay_of_slice_profiles (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hweak : Admissible d.conductor d.weakCoefficients a M L)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (hprof : ∀ t > (0:ℝ), d.CurrentDirichletProfiles t) :
    type_of% (@PhysicalData.poloidal_current_pointwise_decay_from_equations d geo realization hs a M L ha hM hL hweak η₀ η₁ k hc hm htr hi he hv hr) :=
  @PhysicalData.poloidal_current_pointwise_decay_from_equations d geo realization hs a M L ha hM hL hweak η₀ η₁ k hc hm htr hi he hv hr

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.poloidal_current_pointwise_decay (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hweak : Admissible d.conductor d.weakCoefficients a M L)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.poloidal_current_pointwise_decay_of_slice_profiles d geo realization hs a M L ha hM hL hweak) :=
  @PhysicalData.poloidal_current_pointwise_decay_of_slice_profiles d geo realization hs a M L ha hM hL hweak

/-- The azimuthal current reconstruction uses only two spatial derivatives
in the closed conductor at each time being estimated. -/
theorem PhysicalData.poloidal_curl_from_spatial_laplacian (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (hw : ∀ t ≥ (2:ℝ), ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) x)
    (hz : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2) :
    UniformExpBoundFrom (fun t => curl3 (PhysicalData.poloidalFrom (d.wInterior t))) (closure d.conductor) 2 := by
  obtain ⟨K,σ,hK,hσ,decay⟩ := hz
  obtain ⟨R,hR,wall⟩ := geo.bounded.closure.exists_pos_norm_le
  have map : MapsTo liftPhysical (closure d.conductor) (closure d.conductor5) :=
    (show MapsTo liftPhysical d.conductor d.conductor5 from fun x hx => (d.mem_lift_conductor geo x).mpr hx).closure
      (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  refine ⟨K*R,σ,mul_nonneg hK hR.le,hσ,?_⟩
  intro t ht x hx
  have hp : 0 < t := by linarith
  have H := decay t ht _ (map hx)
  have rnorm : ‖rotationGenerator x‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [rotationGenerator_norm_sq,norm3_sq]
    unfold rhoSquared3
    linarith only [sq_nonneg (x 2)]
  change ‖curl3 (PhysicalData.poloidalFrom (d.wInterior t)) x‖ ≤ _
  rw [curl_poloidal_reconstruction (hs t hp.le).2.2.1 (hw t ht _ (map hx)),norm_smul,norm_neg]
  exact (mul_le_mul H (rnorm.trans (wall x hx)) (norm_nonneg _) (mul_nonneg hK (Real.exp_pos _).le)).trans_eq (by ring)

/-- Reconstructing the azimuthal electric current from the lifted Laplacian
preserves its pointwise exponential rate on the closed physical conductor,
including points of the rotation axis. -/
theorem PhysicalData.poloidal_curl_decay_of_laplacian (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t)
    (hz : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2) :
    UniformExpBoundFrom (fun t => curl3 (PhysicalData.poloidalFrom (d.wInterior t))) (closure d.conductor) 2 := by
  exact d.poloidal_curl_from_spatial_laplacian geo hs
    (fun t ht x hx => ((hr t (by linarith)).spatial x hx).of_le (by decide)) hz

end Cowling
