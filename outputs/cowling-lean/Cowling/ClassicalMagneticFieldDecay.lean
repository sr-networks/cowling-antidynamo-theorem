module

public import Cowling.ClassicalToroidalScalarDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- On the closed conductor the toroidal field is the toroidal scalar times
the bounded physical radius. In an active vacuum cavity its magnitude is the
circulation amplitude divided by the radius. These estimates cover all of
physical space, including the axis, walls and unbounded exterior. -/
theorem PhysicalCavitySections.toroidal_field_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (energy : EnergyConclusion d)
    (interior : UniformExpBoundFrom d.qInterior (closure d.conductor5) 2) : UniformExpBoundFrom d.toroidalField univ 2 := by
  classical
  obtain ⟨C,τ,hC,hτ,amp⟩ := P.amplitude_decay vac energy
  have amp₂ : UniformExpBoundFrom (fun t j => c.amplitude j t) univ 2 :=
    ⟨C,τ,hC,hτ,fun t ht j _ => amp t (by linarith) j⟩
  obtain ⟨K,σ,hK,hσ,dec⟩ := uniformExpBounds_common_constants (by norm_num : (0:ℝ) ≤ 2) interior amp₂
  choose δ hδ gap using P.domains.gap
  let S := ∑ j, (δ j)⁻¹
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (hδ j).le)
  have hr : Continuous rho5 := by unfold rho5 rhoSquared5; fun_prop
  obtain ⟨R,hR⟩ := (d.lifted_conductor_open_bounded geo).2.isCompact_closure.exists_bound_of_continuousOn hr.continuousOn
  let A := max R S
  have hA : 0 ≤ A := hS.trans (le_max_right ..)
  refine ⟨K*A,σ,mul_nonneg hK hA,hσ,?_⟩
  intro t ht x _
  let y := liftPhysical x
  have h := dec t ht
  have ht₀ : 0 ≤ t := by linarith
  have hk : 0 ≤ K*Real.exp (-σ*t) := mul_nonneg hK (Real.exp_pos _).le
  have hn : ‖rotationGenerator x‖ = rho5 y := by
    rw [show rho5 y = Real.sqrt (rhoSquared3 x) by rw [rho5,slice_radius],←rotationGenerator_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  rw [PhysicalData.toroidalField,toroidal_reconstruction_generator,norm_smul,Real.norm_eq_abs,hn]
  by_cases hy : y ∈ closure d.conductor5
  · have rle : rho5 y ≤ A := ((le_abs_self _).trans (hR y hy)).trans (le_max_left ..)
    rw [←(hm t ht₀ y hy).2]
    exact (mul_le_mul (h.1 y hy) rle (Real.sqrt_nonneg _) hk).trans_eq (by ring)
  · obtain ⟨val,zero⟩ := vac t ht₀ y hy
    by_cases active : ∃ j, meridian5 y ∈ c.crossSection j
    · obtain ⟨j,hj⟩ := active
      have hgap : δ j ≤ rho5 y := gap j _ (subset_closure hj)
      have hp := (hδ j).trans_le hgap
      have invle : (rho5 y)⁻¹ ≤ A := ((inv_anti₀ (hδ j) hgap).trans
        (Finset.single_le_sum (f := fun i => (δ i)⁻¹) (fun i _ => inv_nonneg.mpr (hδ i).le) (Finset.mem_univ j))).trans (le_max_right ..)
      change |d.q t y| * rho5 y ≤ _
      have sqr : (rho5 y)^2 = rhoSquared5 y := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      rw [val j hj,abs_div,←sqr,abs_of_nonneg (sq_nonneg (rho5 y))]
      calc |c.amplitude j t| / (rho5 y)^2*rho5 y = |c.amplitude j t| * (rho5 y)⁻¹ := by field_simp [hp.ne']
           _ ≤ (K*Real.exp (-σ*t))*A := mul_le_mul (h.2 j (mem_univ _)) invle (inv_nonneg.mpr hp.le) hk
           _ = _ := by ring
    · change |d.q t y| * rho5 y ≤ _
      rw [zero (not_exists.mp active),abs_zero,zero_mul]
      positivity

/-- The physical boundary parametrization supplies these section data. -/
theorem PhysicalCavityParametrization.toroidal_field_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d)
    (hm : d.InteriorExtensionsAgree) (energy : EnergyConclusion d)
    (interior : UniformExpBoundFrom d.qInterior (closure d.conductor5) 2) : UniformExpBoundFrom d.toroidalField univ 2 :=
  P.sections.toroidal_field_decay (d := d) vac hm energy interior

/-- Under the stated classical transmission and local
regularity hypotheses the complete magnetic field decays pointwise on all of
space, and the azimuthal current decays on the closed conductor. -/
theorem PhysicalData.magnetic_field_decay_from_section_data (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (energy : EnergyConclusion d)
    (hz : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t)
    (reg : d.ToroidalPowerRegularity) (equation : d.ToroidalEquation)
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (vac : c.VacuumToroidalValues d) :
    UniformExpBoundFrom d.magneticField univ 2 ∧
      UniformExpBoundFrom (fun t => curl3 (PhysicalData.poloidalFrom (d.wInterior t))) (closure d.conductor) 2 := by
  have force := d.toroidal_forcing_decay_of_poloidal_current geo hc htr hm hi hv hr hz
  have scalar := d.toroidal_scalar_decay geo hs htr hm hc reg equation energy (P.toroidal_wall_decay vac htr hm energy) force
  have tm := P.toroidal_field_decay vac hm energy scalar
  have pm := d.poloidal_field_decay_of_current geo htr hm hi hv hr hz
  obtain ⟨C,σ,hC,hσ,h⟩ := uniformExpBounds_common_constants (by norm_num : (0:ℝ) ≤ 2) pm tm
  refine ⟨⟨2*C,σ,by positivity,hσ,?_⟩,d.poloidal_curl_decay_of_laplacian geo hs hr hz⟩
  intro t ht x hx
  exact (norm_add_le ..).trans ((add_le_add ((h t ht).1 x hx) ((h t ht).2 x hx)).trans_eq (by ring))

/-- Oriented curve data give the same field reconstruction on the associated physical sections. -/
theorem PhysicalData.magnetic_field_decay_from_poloidal_current (d : PhysicalData) (geo : Geometry d.conductor)
    (hs : d.AxisymmetricData) (energy : EnergyConclusion d)
    (hz : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t)
    (reg : d.ToroidalPowerRegularity) (equation : d.ToroidalEquation)
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d) :
    UniformExpBoundFrom d.magneticField univ 2 ∧
      UniformExpBoundFrom (fun t => curl3 (PhysicalData.poloidalFrom (d.wInterior t))) (closure d.conductor) 2 :=
  d.magnetic_field_decay_from_section_data geo hs energy hz hc hm htr hi hv hr reg equation P.sections vac

/-- The Faraday realization supplies the energy and poloidal current estimates for the magnetic reconstruction. -/
theorem PhysicalData.magnetic_field_and_azimuthal_current_decay_from_equations (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hweak : Admissible d.conductor d.weakCoefficients a M L)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t)
    (reg : d.ToroidalPowerRegularity) (equation : d.ToroidalEquation)
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d) :
    UniformExpBoundFrom d.magneticField univ 2 ∧
      UniformExpBoundFrom (fun t => curl3 (PhysicalData.poloidalFrom (d.wInterior t))) (closure d.conductor) 2 := by
  have energy := realization.energy geo ha hM hL hweak
  have hz := d.poloidal_current_pointwise_decay_from_equations geo realization hs ha hM hL hweak hc hm htr hi he hv hr
  exact d.magnetic_field_decay_from_poloidal_current geo hs energy hz hc hm htr hi hv hr reg equation P vac

set_option linter.unusedVariables false in
/-- The earlier formulation also allows callers to supply classical harmonic wall profiles. -/
theorem PhysicalData.magnetic_field_and_azimuthal_current_decay_of_slice_profiles (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hweak : Admissible d.conductor d.weakCoefficients a M L)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (hprof : ∀ t > (0:ℝ), d.CurrentDirichletProfiles t) :
    type_of% (@PhysicalData.magnetic_field_and_azimuthal_current_decay_from_equations d geo realization hs a M L ha hM hL hweak η₀ η₁ k hc hm htr hi he hv hr) :=
  @PhysicalData.magnetic_field_and_azimuthal_current_decay_from_equations d geo realization hs a M L ha hM hL hweak η₀ η₁ k hc hm htr hi he hv hr

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.magnetic_field_and_azimuthal_current_decay (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L)
    (hweak : Admissible d.conductor d.weakCoefficients a M L)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.magnetic_field_and_azimuthal_current_decay_of_slice_profiles d geo realization hs a M L ha hM hL hweak) :=
  @PhysicalData.magnetic_field_and_azimuthal_current_decay_of_slice_profiles d geo realization hs a M L ha hM hL hweak

end Cowling
