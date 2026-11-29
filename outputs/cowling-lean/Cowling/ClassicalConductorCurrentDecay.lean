module

public import Cowling.ClassicalConductorWallForcing
public import Cowling.ClassicalPoloidalCurrentDecay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem PhysicalData.PoloidalConductorRegularity.interiorSlice {d : PhysicalData} (w : d.PoloidalConductorRegularity)
    (t : ℝ) (ht : 0 < t) : d.InteriorCurrentSlice t :=
  ⟨ht,w.spatial t ht,t/2,t+1,half_lt_self ht,by linarith,fun s hs x hx =>
    w.joint s ((half_pos ht).trans_le hs.1) x hx⟩

/-- Pointwise decay of the poloidal current up to every interface follows from
the scalar equations and the sliding dissipation estimate. Higher spatial and mixed
derivatives are required only in the conductor. -/
theorem PhysicalData.current_decay_from_conductor_derivatives (d : PhysicalData) (geo : Geometry d.conductor)
    (budget : ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧ ∀ s ≥ (0:ℝ),
      (∫ t in Ioc s (s+1), d.poloidalDissipation5 t) ≤ P*Real.exp (-γ*s)*d.magneticEnergy 0)
    {η₀ η₁ k : ℝ} (hc : UniformSpatialBounds d η₀ η₁ k)
    (hm : d.InteriorExtensionsAgree) (htr : d.TransmissionRegularity) (he : d.PoloidalEquation)
    (hv : d.VacuumHarmonicity) (ws : d.PoloidalConductorRegularity)
    (far : ∀ s > (0:ℝ), Tendsto (d.w s) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0)) :
    UniformExpBoundFrom (fun t => laplacian (d.wInterior t)) (closure d.conductor5) 2 := by
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  obtain ⟨A⟩ := smooth_conductor_gauss_green ho geo.liftedBoundary hb
  obtain ⟨K,B,hK,hB,wall⟩ := d.variational_wall_forcing_from_conductor geo A
  obtain ⟨M,hM,force⟩ := d.current_forcing_from_vacuum_jet geo A hK hB
  have norms {t p q : ℝ} (hp : 2 ≤ p) (pq : p.HolderConjugate q) (ht : 0 < t) : d.CurrentForcingNorms A M k t p q :=
    force hp pq hc hm htr hv ht (ws.parabolic t ht).spatial (d.parabolic_matched_spatial geo hm htr (ws.parabolic t ht))
      (far t ht) (fun ext data g => wall hp pq hc hm htr he hv ws far ht ext data g)
  obtain ⟨D,hD,work⟩ := d.variational_test_work_from_current_norms geo A hc (T := fun t => 0 < t) ws.interiorSlice hM
    (fun hp pq ht => norms hp pq ht)
  obtain ⟨L,hL,energy⟩ := d.poloidal_energy_from_interior_test_work geo A hc he hM hD
  obtain ⟨Q,hQ,cacc⟩ := d.current_caccioppoli_from_power_bound geo A hc (T := fun t => 0 < t) ws.interiorSlice hL
    (fun {t ε p} ht hε hp => by
      obtain ⟨N,hN⟩ := work ht hε hp
      exact energy (ws.interiorSlice t ht) hε hp N hN)
  obtain ⟨C,hC,steps⟩ := d.current_moser_from_caccioppoli geo hc.eta0_pos hQ ws.interiorSlice cacc
  exact d.current_decay_from_moser_steps geo budget ws.interiorSlice hC steps

end Cowling
