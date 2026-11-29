module

public import Cowling.ClassicalToroidalWallDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The pointwise poloidal current estimate, total-energy decay and the
physical cavity law supply all four toroidal data bounds on each unit window. -/
theorem PhysicalCavitySections.toroidal_data_from_poloidal_current {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (g : ℝ → Fin c.count → ℝ) (vac : c.VacuumToroidalValues d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (hs : d.AxisymmetricData)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    (hi : d.InteriorClassicalRegularity) (hv : d.VacuumHarmonicity) (hr : ∀ s > (0:ℝ), d.CurrentSliceRegularity s)
    (shear : UniformExpBoundFrom d.wInterior (closure d.conductor5) 2 → UniformExpBoundFrom g univ 2)
    (energy : EnergyConclusion d) (hz : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2) :
    UniformExpBoundFrom d.qInterior (closure d.conductor5) 2 ∧
      ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ a ≥ (2:ℝ), d.ToroidalWindowBounds c a (C*Real.exp (-σ*a)) g := by
  obtain ⟨C,σ,hC,hσ,pot⟩ := d.poloidal_weighted_derivatives_decay geo htr hm hi hv hr hz
  have W : UniformExpBoundFrom d.wInterior (closure d.conductor5) 2 := ⟨C,σ,hC,hσ,fun t ht y hy => by
    rw [(hm t (by linarith) y hy).1]; exact (pot t ht y).1⟩
  have f := d.toroidal_forcing_decay_of_poloidal_current geo hc htr hm hi hv hr hz
  have q := d.toroidal_scalar_decay geo hs htr hm hc reg eq energy (P.toroidal_wall_decay vac htr hm energy) f
  exact ⟨q,P.toroidal_window_data_decay g vac energy q f (shear W)⟩

/-- The signed curve integral gives the rotational estimate on any oriented physical parametrization. -/
theorem PhysicalCavityParametrization.toroidal_data_from_poloidal_current {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d) (law : c.FaradayEquation d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree) (hs : d.AxisymmetricData)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    (hi : d.InteriorClassicalRegularity) (hv : d.VacuumHarmonicity) (hr : ∀ s > (0:ℝ), d.CurrentSliceRegularity s)
    (hΩ : ∀ t ≥ (2:ℝ), ∀ y ∈ frontier d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    (energy : EnergyConclusion d) (hz : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2) :
    UniformExpBoundFrom d.qInterior (closure d.conductor5) 2 ∧
      ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ a ≥ (2:ℝ), d.ToroidalWindowBounds c a (C*Real.exp (-σ*a)) :=
  P.sections.toroidal_data_from_poloidal_current (fun t j => c.boundaryFlux j (d.sourceFlux t)) vac htr hm hs hc reg eq hi hv hr
    (P.cavity_shear_decay law hc (fun t ht y hy => ((hr t (by linarith)).spatial y hy).of_le (by decide)) hΩ) energy hz

/-- The full conductor current follows from its poloidal and toroidal
reconstructions, including their one-sided values on the wall. -/
theorem PhysicalData.current_from_spatial_toroidal_gradient (d : PhysicalData) (geo : Geometry d.conductor)
    {D : Set (E 5)} {S : Set (E 3)} (map : MapsTo liftPhysical S D) (sub : D ⊆ closure d.conductor5)
    (hs : d.AxisymmetricData) (hw : ∀ t ≥ (2:ℝ), ∀ x ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) x) (reg : d.ToroidalPowerRegularity)
    (az : UniformExpBoundFrom (fun t => curl3 (PhysicalData.poloidalFrom (d.wInterior t))) S 2)
    (q : UniformExpBoundFrom d.qInterior (closure d.conductor5) 2)
    (g : UniformExpBoundFrom (fun t => gradient (d.qInterior t)) D 2) : UniformExpBoundFrom d.conductorCurrent S 2 := by
  obtain ⟨C,σ,hC,hσ,H⟩ := uniformExpBounds_common_constants (by norm_num : (0:ℝ) ≤ 2) q g
  obtain ⟨R,hR,rad⟩ := (d.lifted_conductor_open_bounded geo).2.closure.exists_pos_norm_le
  have tor : UniformExpBoundFrom (fun t => PhysicalData.poloidalFrom (d.qInterior t)) S 2 := by
    refine ⟨6*((1+R)*C),σ,by positivity,hσ,?_⟩
    intro t ht x hx
    let y := liftPhysical x
    have hy := map hx
    have hz := sub hy
    let m := C*Real.exp (-σ*t)
    have hm : 0 ≤ m := mul_nonneg hC (Real.exp_pos _).le
    have z := H t ht
    have b (i : Fin 5) : |spatialPartial i (d.qInterior t) y| ≤ m :=
      (show _ ≤ ‖gradient (d.qInterior t) y‖ from PiLp.norm_apply_le _ i).trans (z.2 _ hy)
    have scale : m ≤ (1+R)*m := le_mul_of_one_le_left hm (by linarith)
    have rr : 1+‖y‖ ≤ 1+R := add_le_add le_rfl (rad _ hz)
    have result := poloidal_reconstruction_weighted_bound (x := x) (hm.trans scale) ((z.1 y hz).trans scale)
      (fun i => mul_le_mul rr (b i) (abs_nonneg _) (by linarith))
    exact result.trans_eq (by dsimp only [m]; ring)
  obtain ⟨K,τ,hK,hτ,both⟩ := uniformExpBounds_common_constants (by norm_num : (0:ℝ) ≤ 2) az tor
  refine ⟨2*K,τ,by positivity,hτ,?_⟩
  intro t ht x hx
  have tpos : 0 < t := by linarith
  have hz := sub (map hx)
  have hW := hw t ht _ hz
  have rot := (hs t tpos.le).2.2.1
  have split := (classical_current_decomposition d rot hW ((reg.spatial t tpos _ hz).differentiableAt (by decide))).1
  rw [←curl_poloidal_reconstruction rot hW] at split
  rw [split]
  exact (norm_add_le ..).trans ((add_le_add ((both t ht).1 x hx) ((both t ht).2 x hx)).trans_eq (by ring))

/-- Pointwise control of the toroidal scalar and its first derivatives on a
lifted set controls its reconstructed current on the corresponding physical
set. The estimate includes points on the rotation axis. -/
theorem PhysicalData.current_decay_from_toroidal_gradient (d : PhysicalData) (geo : Geometry d.conductor)
    {D : Set (E 5)} {S : Set (E 3)} (map : MapsTo liftPhysical S D) (sub : D ⊆ closure d.conductor5)
    (hs : d.AxisymmetricData) (hw : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (reg : d.ToroidalPowerRegularity)
    (az : UniformExpBoundFrom (fun t => curl3 (PhysicalData.poloidalFrom (d.wInterior t))) S 2)
    (q : UniformExpBoundFrom d.qInterior (closure d.conductor5) 2)
    (g : UniformExpBoundFrom (fun t => gradient (d.qInterior t)) D 2) : UniformExpBoundFrom d.conductorCurrent S 2 := by
  exact d.current_from_spatial_toroidal_gradient geo map sub hs
    (fun t ht x hx => ((hw t (by linarith)).spatial x hx).of_le (by decide)) reg az q g

/-- With the stated classical regularity and the physical circulation equations,
the entire magnetic field decays on all of space, the entire conductor-side
current decays on every interface, and all physical circulation rates decay. -/
theorem PhysicalData.magnetic_field_and_interface_current_decay_from_equations (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hweak : Admissible d.conductor d.weakCoefficients a M L)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t)
    (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    (hΩ : ∀ t ≥ (2:ℝ), ∀ y ∈ frontier d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d) (law : c.FaradayEquation d) :
    UniformExpBoundFrom d.magneticField univ 2 ∧ UniformExpBoundFrom d.conductorCurrent (frontier d.conductor) 2 ∧
      UniformExpBoundFrom (fun t j => deriv (c.amplitude j) t) univ 2 := by
  have energy := realization.energy geo ha hM hL hweak
  have z := d.poloidal_current_pointwise_decay_from_equations geo realization hs ha hM hL hweak hc hm htr hi he hv hr
  obtain ⟨q,data⟩ := P.toroidal_data_from_poloidal_current vac law htr hm hs hc reg eq hi hv hr hΩ energy z
  obtain ⟨grad,node⟩ := P.toroidal_wall_and_circulation_decay vac law htr hm hc reg eq data
  have physical := d.magnetic_field_and_azimuthal_current_decay_from_equations geo realization hs ha hM hL hweak hc hm htr hi he hv hr reg eq P vac
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun x hx => (d.mem_lift_conductor geo x).mpr hx).closure
    (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  have map : MapsTo liftPhysical (frontier d.conductor) (frontier d.conductor5) := by
    intro y hy
    rw [geo.isOpen.frontier_eq] at hy
    exact (d.lifted_conductor_open_bounded geo).1.frontier_eq.symm ▸ ⟨lift hy.1,fun h => hy.2 ((d.mem_lift_conductor geo y).mp h)⟩
  obtain ⟨C,σ,hC,hσ,bound⟩ := physical.2
  exact ⟨physical.1,d.current_decay_from_toroidal_gradient geo map frontier_subset_closure hs hr reg
    ⟨C,σ,hC,hσ,fun t ht x hx => bound t ht x (frontier_subset_closure hx)⟩ q grad,node⟩

set_option linter.unusedVariables false in
/-- The earlier formulation also allows callers to supply classical harmonic wall profiles. -/
theorem PhysicalData.magnetic_field_and_interface_current_decay_of_slice_profiles (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hweak : Admissible d.conductor d.weakCoefficients a M L)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hi : d.InteriorClassicalRegularity)
    (he : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    (hr : ∀ t > (0:ℝ), d.CurrentSliceRegularity t) (hprof : ∀ t > (0:ℝ), d.CurrentDirichletProfiles t) :
    type_of% (@PhysicalData.magnetic_field_and_interface_current_decay_from_equations d geo realization hs a M L ha hM hL hweak η₀ η₁ k hc hm htr hi he hv hr) :=
  @PhysicalData.magnetic_field_and_interface_current_decay_from_equations d geo realization hs a M L ha hM hL hweak η₀ η₁ k hc hm htr hi he hv hr

set_option linter.unusedVariables false in
/-- This statement retains the original smooth Dirichlet solvability parameter. -/
theorem PhysicalData.magnetic_field_and_interface_current_decay (d : PhysicalData) (geo : Geometry d.conductor)
    (realization : ClassicalFaradayRealization d) (hs : d.AxisymmetricData)
    {a M L : ℝ} (ha : 0 < a) (hM : a ≤ M) (hL : 0 ≤ L) (hweak : Admissible d.conductor d.weakCoefficients a M L)
    (hext : ∀ b : E 5 → ℝ, ContDiff ℝ ∞ b → Nonempty (ClassicalDirichletProfile d.conductor5 b)) :
    type_of% (@PhysicalData.magnetic_field_and_interface_current_decay_of_slice_profiles d geo realization hs a M L ha hM hL hweak) :=
  @PhysicalData.magnetic_field_and_interface_current_decay_of_slice_profiles d geo realization hs a M L ha hM hL hweak

end Cowling
