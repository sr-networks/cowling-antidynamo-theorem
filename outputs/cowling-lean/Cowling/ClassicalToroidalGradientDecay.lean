module

public import Cowling.ClassicalInterfaceCurrentDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The physical cavity equations close the wall feedback, so the two-point
estimate bounds the toroidal gradient throughout the closed conductor at
the end of each unit time interval. -/
theorem PhysicalCavitySections.toroidal_window_gradient {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (g : ℝ → Fin c.count → ℝ) (vac : c.VacuumToroidalValues d) (odeBound : d.CavityRateEstimate c g)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a U : ℝ}, 0 < a → 0 ≤ U → d.ToroidalWindowBounds c a U g →
      ∀ x ∈ closure d.conductor5, ‖gradient (d.qInterior (a+1)) x‖ ≤ K*U := by
  obtain ⟨K,hK,ode⟩ := P.toroidal_window_wall_and_nodes g vac odeBound htr hm hc reg eq
  obtain ⟨_,J,_,hJ,par⟩ := P.toroidal_wall_and_bulk_feedback g vac htr hm hc reg eq (ε := 1) zero_lt_one
  let N := max K (J*(2+K))
  refine ⟨N,hK.trans_le (le_max_left ..),?_⟩
  intro a U ha hU data
  let X := (1+K)*U
  have hX : 0 ≤ X := mul_nonneg (by positivity) hU
  have H := ode ha hU data
  have rate (t) (ht : t ∈ Ioc a (a+1)) (j) : |deriv (fun s => (s-a)*c.amplitude j s) t| ≤ X := by
    have hI := Ioc_subset_Icc_self ht
    have time := (P.amplitude_time_c1 vac htr hm reg j (ha.trans_le hI.1)).differentiableAt_one.hasDerivAt
    have dt := (((hasDerivAt_id' t).sub_const a).mul time).deriv
    simp only [Pi.mul_def,one_mul] at dt
    rw [dt]
    exact (abs_add_le ..).trans ((add_le_add (data.amplitude t hI j) ((H t hI).2 j)).trans_eq (by dsimp only [X]; ring))
  have ht : a+1 ∈ Ioc a (a+1) := ⟨by linarith,le_rfl⟩
  have inside := (par ha hU hX data rate).2 (a+1) ht
  have wall := (H (a+1) (Ioc_subset_Icc_self ht)).1
  intro x hx
  by_cases hin : x ∈ d.conductor5
  · have h := inside x hin
    rw [show a+1-a = 1 by ring,one_smul] at h
    exact h.trans ((show J*(U+X) = (J*(2+K))*U by dsimp only [X]; ring).le.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hU))
  · have h := wall x ((d.lifted_conductor_open_bounded geo).1.frontier_eq.symm ▸ ⟨hx,hin⟩)
    rw [show a+1-a = 1 by ring,one_smul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hU)

/-- Oriented wall curves provide the physical signed rotational flux in this estimate. -/
theorem PhysicalCavityParametrization.toroidal_window_gradient {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d) (law : c.FaradayEquation d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a U : ℝ}, 0 < a → 0 ≤ U → d.ToroidalWindowBounds c a U →
      ∀ x ∈ closure d.conductor5, ‖gradient (d.qInterior (a+1)) x‖ ≤ K*U :=
  P.sections.toroidal_window_gradient (fun t j => c.boundaryFlux j (d.sourceFlux t)) vac (P.cavity_derivative_wall_bound law hc reg) htr hm hc reg eq

/-- Decay of the four measured toroidal data on each unit interval gives
pointwise exponential decay of the toroidal gradient up to every interface. -/
theorem PhysicalCavitySections.toroidal_gradient_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (g : ℝ → Fin c.count → ℝ) (vac : c.VacuumToroidalValues d) (odeBound : d.CavityRateEstimate c g)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    (data : ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ a ≥ (2:ℝ), d.ToroidalWindowBounds c a (C*Real.exp (-σ*a)) g) :
    UniformExpBoundFrom (fun t => gradient (d.qInterior t)) (closure d.conductor5) 2 := by
  obtain ⟨C,σ,hC,hσ,windows⟩ := data
  obtain ⟨K,hK,estimate⟩ := P.toroidal_window_gradient g vac odeBound htr hm hc reg eq
  apply UniformExpBoundFrom.extend_over_compact (t := 3) (d.lifted_conductor_open_bounded geo).2.isCompact_closure
    (fun q hq => (joint_spatial_gradient_continuousAt (reg.joint q.1 (by linarith only [hq.1.1]) q.2 hq.2)).continuousWithinAt)
  refine ⟨K*C*Real.exp σ,σ,by positivity,hσ,?_⟩
  intro t ht x hx
  have h := estimate (a := t-1) (by linarith only [ht]) (mul_nonneg hC (Real.exp_pos _).le) (windows _ (by linarith only [ht])) x hx
  rw [sub_add_cancel] at h
  exact h.trans_eq (by rw [show -σ*(t-1) = σ+ -σ*t by ring,Real.exp_add]; ring)

/-- Oriented wall curves provide the physical signed rotational flux in this estimate. -/
theorem PhysicalCavityParametrization.toroidal_gradient_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d) (law : c.FaradayEquation d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    (data : ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ a ≥ (2:ℝ), d.ToroidalWindowBounds c a (C*Real.exp (-σ*a))) :
    UniformExpBoundFrom (fun t => gradient (d.qInterior t)) (closure d.conductor5) 2 :=
  P.sections.toroidal_gradient_decay (fun t j => c.boundaryFlux j (d.sourceFlux t)) vac (P.cavity_derivative_wall_bound law hc reg) htr hm hc reg eq data

end Cowling
