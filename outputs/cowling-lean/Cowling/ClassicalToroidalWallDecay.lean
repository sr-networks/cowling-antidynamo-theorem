module

public import Cowling.ClassicalToroidalWallClosure
public import Cowling.ClassicalMagneticFieldDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Four physical estimates give one pair of constants on every unit window.
The time used in the exponential is the start of the window. -/
theorem PhysicalCavitySections.toroidal_window_data_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (g : ℝ → Fin c.count → ℝ) (vac : c.VacuumToroidalValues d) (energy : EnergyConclusion d)
    (scalar : UniformExpBoundFrom d.qInterior (closure d.conductor5) 2) (force : UniformExpBoundFrom d.forcing5 (closure d.conductor5) 2)
    (shear : UniformExpBoundFrom g univ 2) :
    ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ a ≥ (2:ℝ), d.ToroidalWindowBounds c a (C*Real.exp (-σ*a)) g := by
  obtain ⟨C₁,σ₁,h₁,p₁,b₁⟩ := uniformExpBounds_common_constants (by norm_num : (0:ℝ) ≤ 2) scalar force
  obtain ⟨U,τ,hU,hτ,amp⟩ := P.amplitude_decay vac energy
  have amps : UniformExpBoundFrom (fun t j => c.amplitude j t) univ 2 := ⟨U,τ,hU,hτ,fun t ht j _ => amp t (by linarith) j⟩
  obtain ⟨C₂,σ₂,h₂,p₂,b₂⟩ := uniformExpBounds_common_constants (by norm_num : (0:ℝ) ≤ 2) amps shear
  refine ⟨C₁+C₂,min σ₁ σ₂,add_nonneg h₁ h₂,lt_min p₁ p₂,?_⟩
  intro a ha
  have relax {C σ t : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) (large : C ≤ C₁+C₂) (slow : min σ₁ σ₂ ≤ σ) (ht : a ≤ t) :
      C*Real.exp (-σ*t) ≤ (C₁+C₂)*Real.exp (-(min σ₁ σ₂)*a) := by
    have exp := (exp_neg_mul_le_of_time_le hσ.le ht).trans (exp_neg_mul_le_of_rate_le slow (by linarith only [ha]))
    exact mul_le_mul large exp (Real.exp_pos _).le (hC.trans large)
  have left {t : ℝ} (ht : a ≤ t) := relax h₁ p₁ (le_add_of_nonneg_right h₂) (min_le_left ..) ht
  have right {t : ℝ} (ht : a ≤ t) := relax h₂ p₂ (le_add_of_nonneg_left h₁) (min_le_right ..) ht
  exact ⟨fun t ht x hx => ((b₁ t (ha.trans ht.1)).1 x hx).trans (left ht.1),
    fun t ht x hx => ((b₁ t (ha.trans ht.1)).2 x (subset_closure hx)).trans (left ht.1),
    fun t ht j => ((b₂ t (ha.trans ht.1)).1 j (mem_univ _)).trans (right ht.1),
    fun t ht j => ((b₂ t (ha.trans ht.1)).2 j (mem_univ _)).trans (right ht.1)⟩

/-- Oriented wall curves provide the physical signed rotational flux in this estimate. -/
theorem PhysicalCavityParametrization.toroidal_window_data_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d) (energy : EnergyConclusion d)
    (scalar : UniformExpBoundFrom d.qInterior (closure d.conductor5) 2) (force : UniformExpBoundFrom d.forcing5 (closure d.conductor5) 2)
    (shear : UniformExpBoundFrom (fun t j => c.boundaryFlux j (d.sourceFlux t)) univ 2) :
    ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ a ≥ (2:ℝ), d.ToroidalWindowBounds c a (C*Real.exp (-σ*a)) :=
  P.sections.toroidal_window_data_decay (fun t j => c.boundaryFlux j (d.sourceFlux t)) vac energy scalar force shear

/-- The toroidal conductor-side gradient on every wall and the time
derivatives of all the physical circulations decay exponentially.
Continuity on the first compact interval extends the result to time two. -/
theorem PhysicalCavitySections.toroidal_wall_and_circulation_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavitySections geo c) (g : ℝ → Fin c.count → ℝ) (vac : c.VacuumToroidalValues d) (odeBound : d.CavityRateEstimate c g)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    (data : ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ a ≥ (2:ℝ), d.ToroidalWindowBounds c a (C*Real.exp (-σ*a)) g) :
    UniformExpBoundFrom (fun t => gradient (d.qInterior t)) (frontier d.conductor5) 2 ∧
      UniformExpBoundFrom (fun t j => deriv (c.amplitude j) t) univ 2 := by
  obtain ⟨C,σ,hC,hσ,windows⟩ := data
  obtain ⟨K,hK,endpoint⟩ := P.toroidal_window_wall_and_nodes g vac odeBound htr hm hc reg eq
  let M := K*C*Real.exp σ
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hK.le hC) (Real.exp_pos _).le
  have each (t : ℝ) (ht : 3 ≤ t) : (∀ y ∈ frontier d.conductor5, ‖gradient (d.qInterior t) y‖ ≤ M*Real.exp (-σ*t)) ∧
      ∀ j, |deriv (c.amplitude j) t| ≤ M*Real.exp (-σ*t) := by
    have h := endpoint (a := t-1) (by linarith) (mul_nonneg hC (Real.exp_pos _).le) (windows _ (by linarith)) t
      (show t ∈ Icc (t-1) (t-1+1) from ⟨by linarith,by linarith⟩)
    have scale : K*(C*Real.exp (-σ*(t-1))) = M*Real.exp (-σ*t) := by
      rw [show -σ*(t-1) = σ+ -σ*t by ring,Real.exp_add]; dsimp only [M]; ring
    simpa only [show t-(t-1) = 1 by ring,one_smul,one_mul,scale] using h
  have wallC := (d.lifted_conductor_open_bounded geo).2.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  constructor
  · apply UniformExpBoundFrom.extend_over_compact (t := 3) wallC _
      ⟨M,σ,hM,hσ,fun t ht => (each t ht).1⟩
    exact fun q hq => (joint_spatial_gradient_continuousAt (reg.joint q.1 (by linarith only [hq.1.1]) q.2 (frontier_subset_closure hq.2))).continuousWithinAt
  · apply UniformExpBoundFrom.extend_over_compact (t := 3) isCompact_univ _
      ⟨M,σ,hM,hσ,fun t ht j _ => (each t ht).2 j⟩
    intro q hq
    have hx := ((P.amplitude_time_c1 vac htr hm reg q.2 (by linarith only [hq.1.1] : 0 < q.1)).derivWithin (m := 0) (by decide)).continuousAt
    have fixed : ∀ᶠ p : ℝ × Fin c.count in 𝓝 q, p.2 = q.2 :=
      continuous_snd.continuousAt.tendsto ((isOpen_discrete ({q.2} : Set (Fin c.count))).mem_nhds (mem_singleton _))
    apply ContinuousAt.continuousWithinAt
    apply (hx.comp continuous_fst.continuousAt).congr_of_eventuallyEq
    filter_upwards [fixed] with p hp
    change deriv (c.amplitude p.2) p.1 = deriv (c.amplitude q.2) p.1
    rw [hp]

/-- Oriented wall curves provide the physical signed rotational flux in this estimate. -/
theorem PhysicalCavityParametrization.toroidal_wall_and_circulation_decay {d : PhysicalData} {geo : Geometry d.conductor}
    {c : CavityFamily} (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d) (law : c.FaradayEquation d)
    (htr : d.TransmissionRegularity) (hm : d.InteriorExtensionsAgree)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k) (reg : d.ToroidalPowerRegularity) (eq : d.ToroidalEquation)
    (data : ∃ C σ : ℝ, 0 ≤ C ∧ 0 < σ ∧ ∀ a ≥ (2:ℝ), d.ToroidalWindowBounds c a (C*Real.exp (-σ*a))) :
    UniformExpBoundFrom (fun t => gradient (d.qInterior t)) (frontier d.conductor5) 2 ∧
      UniformExpBoundFrom (fun t j => deriv (c.amplitude j) t) univ 2 :=
  P.sections.toroidal_wall_and_circulation_decay (fun t j => c.boundaryFlux j (d.sourceFlux t)) vac (P.cavity_derivative_wall_bound law hc reg) htr hm hc reg eq data

end Cowling
