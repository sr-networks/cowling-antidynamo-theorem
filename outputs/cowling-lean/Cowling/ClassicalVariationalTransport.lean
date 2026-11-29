module

public import Cowling.ClassicalVacuumCoreDensity
public import Cowling.ClassicalPhysicalBoundaryForcing

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The discrepancy between the physical normal current and its exterior
harmonic flux equals the Poisson discrepancy of exterior transport. The
vacuum time derivative is the harmonic part supplied by the equation. -/
theorem PhysicalData.current_wall_poisson_decomposition (d : PhysicalData) (geo : Geometry d.conductor)
    (A : ConductorWallArea d.conductor5 geo.liftedBoundary)
    (hm : d.InteriorExtensionsAgree) (htx : d.TransmissionRegularity) (hp : d.PoloidalEquation) (hv : d.VacuumHarmonicity)
    {t : ℝ} (ht : 0 < t) (hs : d.PoloidalWallSmoothness t)
    (hr : ∀ x ∈ (closure d.conductor5)ᶜ, SpatialTimeThreeAt (fun m : ℝ × E 5 => d.w m.1 m.2) (t,x))
    (hfar : Tendsto (fun x => deriv (fun s => d.w s x) t) (vacuumInfinity (closure d.conductor5)ᶜ) (𝓝 0))
    {X : VacuumCoreExhaustion d.conductor5} {f v L F u J} (h : X.Extension f v L) (k : X.Extension F u J)
    (data : EqOn f (fun x => d.eta t x*laplacian (d.wInterior t) x) (frontier d.conductor5))
    (hF : ContDiff ℝ 2 (F : E 5 → ℝ))
    (matchF : ∀ y : ↥(frontier d.conductor5), (F : E 5 → ℝ) =ᶠ[𝓝[closure (closure d.conductor5)ᶜ] (y:E 5)]
      poloidalTransport (d.liftedVelocity t) (d.a t) (d.w t)) (b : VacuumEnergyTest ⊤) :
    let z := laplacian (d.wInterior t)
    let C (x : E 5) := d.eta t x*fderiv ℝ z x (A.normal x)+
      (fderiv ℝ (d.eta t) x (A.normal x)-inner ℝ (A.normal x) (d.liftedVelocity t x))*z x
    (∫ x, b x*C x ∂(A.measure : Measure (E 5)))-vacuumCoreFlux d.conductor5 L f b =
      (∫ x, b x*fderiv ℝ (F : E 5 → ℝ) x (A.normal x) ∂(A.measure : Measure (E 5)))-vacuumCoreFlux d.conductor5 J F b := by
  intro z C
  obtain ⟨ho,hb⟩ := d.lifted_conductor_open_bounded geo
  let G := d.conductor5
  let D := (closure G)ᶜ
  let U (x : E 5) := deriv (fun s => d.w s x) t
  let P := poloidalTransport (d.liftedVelocity t) (d.a t) (d.w t)
  have hu := d.vacuum_time_harmonic geo htx hv ht hs hr hfar
  have jump (y : ↥(frontier G)) : U y+P y = d.eta t y*z y ∧
      HasVacuumNormalTrace (fun x => U x+P x) y (smoothWallNormal geo.liftedBoundary y) (C y) := by
    obtain ⟨W,hW,side⟩ := hs.exterior y
    rw [show C y = d.eta t y*fderiv ℝ z y (smoothWallNormal geo.liftedBoundary y)+
      (fderiv ℝ (d.eta t) y (smoothWallNormal geo.liftedBoundary y)-inner ℝ (smoothWallNormal geo.liftedBoundary y) (d.liftedVelocity t y))*z y by
        dsimp only [C]; rw [A.normal_eq y]; rfl]
    exact d.poloidal_total_wall_trace geo hm htx hp hv ht y (hs.interior y) hW side (hs.diffusivity y) (hs.reaction y) (hs.velocity y)
  have boundary : EqOn U (f-F : VacuumEnergyTest ⊤) (frontier D) := by
    intro x hx
    let y : ↥(frontier G) := ⟨x,(smooth_vacuum_frontier ho geo.liftedBoundary) ▸ hx⟩
    have h₁ := (jump y).1
    have h₂ := data y.property
    have h₃ := (matchF y).self_of_nhdsWithin (frontier_subset_closure hx)
    change U x = f x-F x
    change U x+P x = d.eta t x*z x at h₁
    change f x = d.eta t x*z x at h₂
    change F x = P x at h₃
    linarith only [h₁,h₂,h₃]
  let H : ClassicalDirichletProfile G (f-F : VacuumEnergyTest ⊤) :=
    ⟨U,hu.congr_datum boundary,fun x hx => d.vacuum_time_wall_extension htx ht hs ⟨x,hx⟩⟩
  let Q := H.normalDerivative A ho hb
  let N (x : E 5) := fderiv ℝ (F : E 5 → ℝ) x (A.normal x)
  have wall (y : ↥(frontier G)) : C y = Q y+N y := by
    have hP := vacuum_normal_trace_of_side ho geo.liftedBoundary y (hF.differentiable (by decide) y) (matchF y)
    have hU := (H.normalDerivative_spec A ho hb).2 y
    have total := vacuum_normal_trace_unique (jump y).2 (hU.add hP)
    exact total.trans (congrArg (Q y+·) (congrArg (fderiv ℝ (F : E 5 → ℝ) y) (A.normal_eq y).symm))
  let ν : Measure (E 5) := A.measure
  have eq : (∫ x, b x*C x ∂ν) = (∫ x, b x*Q x ∂ν)+(∫ x, b x*N x ∂ν) := by
    rw [←integral_add (f := fun x => b x*Q x) (g := fun x => b x*N x)
      (A.integrable_continuous hb (b.continuous.mul (H.normalDerivative_spec A ho hb).1))
      (A.integrable_continuous hb (b.continuous.mul ((hF.continuous_fderiv (by decide)).clm_apply A.normal_continuous)))]
    apply integral_congr_ae (A.carried.mono _)
    intro x hx
    change b x*C x = b x*Q x+b x*N x
    rw [wall ⟨x,hx⟩,mul_add]
  obtain ⟨a,M,test⟩ := X.extension_exists b
  let form := vacuumExteriorFunctional G M
  have pair (g : VacuumEnergyTest ⊤) : vacuumCoreFlux G M b g = form g :=
    (test.flux_eq_exterior ho geo.liftedBoundary g).trans (vacuum_exterior_functional_apply G M g).symm
  have time := test.flux_of_classical A ho hb (f-F) H
  rw [pair,map_sub] at time
  rw [h.flux_symmetric test,k.flux_symmetric test,pair,pair,eq]
  change form f-form F = ∫ x, b x*Q x ∂ν at time
  change (∫ x, b x*Q x ∂ν)+(∫ x, b x*N x ∂ν)-form f = (∫ x, b x*N x ∂ν)-form F
  linarith only [time]

end Cowling
