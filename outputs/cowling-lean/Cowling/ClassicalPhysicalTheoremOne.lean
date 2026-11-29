module

public import Cowling.ClassicalCoefficientEquations
public import Cowling.ClassicalConductorCurrentDecay
public import Cowling.ClassicalParabolicEnergy
public import Cowling.ClassicalVacuumFalloff

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The pointwise estimates follow from the conductor current, the matched spatial potential,
and the signed Faraday law on each vacuum component. The reconstructed current includes both
components on the conductor side of every interface. -/
theorem PhysicalCavitySections.pointwise_from_conductor_current {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (hs : d.AxisymmetricData)
    (energy : EnergyConclusion d)
    (hz : UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (hv : d.VacuumHarmonicity)
    (w : ∀ t > (0:ℝ), d.PoloidalParabolicRegularity t)
    (far : ∀ t > (0:ℝ), Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0))
    (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    (vac : c.VacuumToroidalValues d) (law : P.SurfaceFaradayEquation (d := d))
    (hΩ : ∀ t ≥ (2:ℝ), ∀ y ∈ frontier d.conductor5, ContDiffAt ℝ 1 (d.omega t) y) :
    StrongConclusion d ∧ UniformExpBoundFrom (fun t j => deriv (c.amplitude j) t) univ 2 := by
  have spatial (t : ℝ) (ht : 2 ≤ t) := (w t (by linarith)).spatial
  have pot := d.weighted_poloidal_derivatives_from_spatial_slices geo htr hm hv
    (fun t ht => ⟨d.parabolic_matched_spatial geo hm htr (w t (by linarith)),far t (by linarith)⟩) hz
  have force := d.toroidal_forcing_from_weighted_potential geo hc htr hm
    (fun t ht x hx => (spatial t ht x hx).of_le (by decide)) pot
  have q := d.toroidal_scalar_decay geo hs htr hm hc reg eq energy (P.toroidal_wall_decay vac htr hm energy) force
  obtain ⟨C,σ,hC,hσ,H⟩ := pot
  have W : UniformExpBoundFrom d.wInterior (closure d.conductor5) 2 := ⟨C,σ,hC,hσ,fun t ht y hy => by
    rw [(hm t (by linarith) y hy).1]; exact (H t ht y).1⟩
  let g := fun t j => (P.area j).normalFlux (d.sourceFlux t)
  have data := P.toroidal_window_data_decay g vac energy q force (P.surface_shear_decay hc spatial reg hΩ W)
  have ode := P.rate_estimate_from_surface_equation law hc reg
  have grad := P.toroidal_gradient_decay g vac ode htr hm hc reg eq data
  have rates := (P.toroidal_wall_and_circulation_decay g vac ode htr hm hc reg eq data).2
  have pol : UniformExpBoundFrom d.poloidalField univ 2 := by
    refine ⟨6*C,σ,by positivity,hσ,?_⟩
    intro t ht x _
    have h := H t ht (liftPhysical x)
    exact (poloidal_reconstruction_weighted_bound (mul_nonneg hC (Real.exp_pos _).le) h.1 h.2).trans_eq (by ring)
  obtain ⟨R,τ,hR,hτ,both⟩ := uniformExpBounds_common_constants (by norm_num : (0:ℝ) ≤ 2) pol
    (P.toroidal_field_decay vac hm energy q)
  have field : UniformExpBoundFrom d.magneticField univ 2 :=
    ⟨2*R,τ,by positivity,hτ,fun t ht x hx => (norm_add_le ..).trans
      ((add_le_add ((both t ht).1 x hx) ((both t ht).2 x hx)).trans_eq (by ring))⟩
  have lift := (show MapsTo liftPhysical d.conductor d.conductor5 from fun x hx => (d.mem_lift_conductor geo x).mpr hx).closure
    (physicalLiftLinear.continuous.congr physicalLiftLinear_apply)
  have az := d.poloidal_curl_from_spatial_laplacian geo hs spatial hz
  have current := d.current_from_spatial_toroidal_gradient geo lift Subset.rfl hs spatial reg az q grad
  exact ⟨strong_conclusion_of_uniform_estimates field current,rates⟩

/-- With global coefficient representatives, both classical conclusions follow under
parabolic regularity on both sides of each wall and the extra interior differentiations
in the current equation. The signed law controls each physical cavity circulation. -/
theorem PhysicalData.classical_decay_from_conductor_derivatives (d : PhysicalData)
    (ho : IsOpen d.conductor) (hb : Bornology.IsBounded d.conductor) (hconn : IsConnected d.conductor)
    (rot : ∀ θ x, rotate θ x ∈ d.conductor ↔ x ∈ d.conductor)
    (wall : SmoothBoundary d.conductor) (liftWall : SmoothBoundary d.conductor5)
    (C : ↥(toroidalCavities (geometry_of_smooth_conductor ho hb hconn rot wall liftWall)) → ℝ → ℝ) (hs : d.AxisymmetricData)
    (meas : d.MeasurableCoefficients)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity)
    (hdiv : d.MagneticDivergenceFree) (hv : d.VacuumMagneticEquations)
    (hp : d.PoloidalEquation) (he : d.VacuumHarmonicity) (hq : d.ToroidalEquation)
    (vac : d.ComponentVacuumToroidalValues (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) C)
    (law : d.ComponentFaradayEquation (geometry_of_smooth_conductor ho hb hconn rot wall liftWall) C)
    (w : d.PoloidalConductorRegularity) (reg : d.ToroidalPowerRegularity)
    (hΩ : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (time : d.ExteriorTimeFalloff) :
    NoteTheorem1Target d ∧ UniformExpBoundFrom (fun t V => deriv (C V) t) univ 2 := by
  let geo := geometry_of_smooth_conductor ho hb hconn rot wall liftWall
  let P := physicalCavityFamily.sections geo C
  have values := physicalCavityFamily.vacuum_values_of_components geo vac
  have flux := physicalCavityFamily.faraday_of_components geo law
  obtain ⟨x,hx⟩ := geo.connected.nonempty
  have ell := hc.ellipticity 0 le_rfl _ (subset_closure ((d.mem_lift_conductor geo x).mpr hx))
  have coeff (t : ℝ) (ht : 0 < t) (y : E 5) (hy : y ∈ closure d.conductor5) (f : E 5 → ℝ)
      (hf : f ∈ [d.eta t,d.a t,d.vz t,d.omega t]) : ContDiffAt ℝ 1 f y := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact ((hc.eta_c2 t ht.le).1.of_le (by decide)).contDiffAt
    · exact ((hc.a_c2 t ht.le).1.of_le (by decide)).contDiffAt
    · exact ((hc.velocity_c2 t ht.le 4).1.of_le (by decide)).contDiffAt
    · exact hΩ t ht y hy
  obtain ⟨energy,budget⟩ := d.classical_energy_from_parabolic_equations ho hb hconn rot wall liftWall C hs
    hc.eta0_pos (ell.1.trans ell.2) (hc.classical_energy_bounds (fun t ht y hy => hΩ t ht y (subset_closure hy)))
    meas coeff hm htr hdiv hv hp hq vac law w.parabolic reg h₀ initial hfield time
  have far (t : ℝ) (ht : 0 < t) : Tendsto (d.w t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0) := by
    obtain ⟨K,R,_,H⟩ := hfield t ht
    exact axisymmetric_vacuum_limit (hs t ht.le).1 (fun x hx => (H x hx).1)
  have z := d.current_decay_from_conductor_derivatives geo budget hc hm htr hp he w far
  obtain ⟨strong,rates⟩ := P.pointwise_from_conductor_current hs energy z hc hm htr he w.parabolic far reg hq
    values flux (fun t ht y hy => hΩ t (by linarith) y (frontier_subset_closure hy))
  exact ⟨⟨energy,strong⟩,physicalCavityFamily.component_rate_decay geo rates⟩

/-- Theorem 1 gives energy decay from time zero, pointwise field and current decay from time two,
and exponential decay of every cavity circulation rate. The coefficient bounds and the extra
spatial and mixed derivatives of the solution are taken on the closed conductor. -/
theorem PhysicalData.classical_theorem_one (d : PhysicalData)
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
    (w : d.PoloidalConductorRegularity) (reg : d.ToroidalPowerRegularity)
    (hΩ : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 1 (d.omega t) y)
    (h₀ : d.HasFiniteMagneticEnergy 0)
    (initial : ∀ x : E 3, ContinuousWithinAt (fun p : ℝ × E 3 => d.magneticField p.1 p.2) (Ici (0:ℝ) ×ˢ univ) (0,x))
    (hfield : ∀ t > (0:ℝ), ∃ K R : ℝ, 0 ≤ K ∧ ∀ x : E 3, R < ‖x‖ →
      |d.w t (liftPhysical x)| ≤ K/(1+‖x‖)^3 ∧ ‖gradient (d.w t) (liftPhysical x)‖ ≤ K/(1+‖x‖)^4)
    (time : d.ExteriorTimeFalloff) :
    NoteTheorem1Target d ∧ UniformExpBoundFrom (fun t V => deriv (C V) t) univ 2 := by
  let geo := geometry_of_smooth_conductor ho hb hconn rot wall liftWall
  obtain ⟨S⟩ := hc.extension geo hs
  have W : S.data.PoloidalConductorRegularity :=
    ⟨fun t ht => ⟨ht,(w.parabolic t ht).interior,(w.parabolic t ht).laplacian,
      (w.parabolic t ht).vacuum,(w.parabolic t ht).exterior⟩,w.spatial,w.joint⟩
  exact S.data.classical_decay_from_conductor_derivatives ho hb hconn rot wall liftWall C
    (S.axisymmetric hs) (S.measurable geo meas) (S.uniform_bounds hc) hm htr hdiv hv
    (S.poloidal_equation hp) he (S.toroidal_equation hq) vac (S.component_faraday geo law)
    W ⟨reg.spatial,reg.joint⟩ hΩ h₀ initial hfield time

/-- Taking the two physical essential suprema gives the sum of norms in the
manuscript. The vacuum is included in the field norm and each conductor-side
wall value is already controlled by the pointwise estimate. -/
theorem StrongConclusion.field_current_norms {d : PhysicalData} (strong : StrongConclusion d)
    (ho : IsOpen d.conductor) :
    ∃ A σ : ℝ, 0 ≤ A ∧ 0 < σ ∧ ∀ t ≥ (2:ℝ),
      eLpNormEssSup (d.magneticField t) volume + eLpNormEssSup (d.conductorCurrent t) (volume.restrict d.conductor) ≤
        ENNReal.ofReal (A*Real.exp (-σ*t)) := by
  obtain ⟨C,σ,hC,hσ,bound⟩ := strong
  refine ⟨2*C,σ,by positivity,hσ,?_⟩
  intro t ht
  have b := eLpNormEssSup_le_of_ae_bound (ae_of_all volume (bound t ht).1)
  have j := eLpNormEssSup_le_of_ae_bound ((ae_restrict_mem (μ := volume) ho.measurableSet).mono
    (fun x hx => (bound t ht).2 x (subset_closure hx)))
  apply (add_le_add b j).trans_eq
  have h : 0 ≤ C*Real.exp (-σ*t) := mul_nonneg hC (Real.exp_pos _).le
  rw [←ENNReal.ofReal_add h h]
  congr 1
  ring

end Cowling
