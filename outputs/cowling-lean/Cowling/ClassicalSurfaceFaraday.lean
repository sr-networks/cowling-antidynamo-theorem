module

public import Cowling.ClassicalCavityNormalFlux
public import Cowling.ClassicalCavityWallValue

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The two physical fluxes have continuously differentiable conductor-side
representatives at positive radius under the classical wall regularity. -/
theorem PhysicalData.cavity_wall_fluxes_c1 (d : PhysicalData) {t : ℝ} {x : E 2} (hp : x 0 ≠ 0)
    (hw : ContDiffAt ℝ 2 (d.wInterior t) (meridionalPoint x)) (hq : ContDiffAt ℝ 2 (d.qInterior t) (meridionalPoint x))
    (coeff : ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f (meridionalPoint x)) :
    ContDiffAt ℝ 1 (d.toroidalFlux t) x ∧ ContDiffAt ℝ 1 (d.sourceFlux t) x := by
  have mj : ContDiff ℝ ∞ meridionalPoint := by rw [←funext meridianLiftLinear_apply]; exact meridianLiftLinear.contDiff
  let r := (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ)
  have rad : ContDiffAt ℝ 1 (fun p : E 2 => p 0) x := r.contDiff.contDiffAt
  have η := (coeff (d.eta t) (by simp)).comp (f := meridionalPoint) x (mj.of_le (by simp)).contDiffAt
  have a := (coeff (d.a t) (by simp)).comp (f := meridionalPoint) x (mj.of_le (by simp)).contDiffAt
  have vz := (coeff (d.vz t) (by simp)).comp (f := meridionalPoint) x (mj.of_le (by simp)).contDiffAt
  have angular := (coeff (d.omega t) (by simp)).comp (f := meridionalPoint) x (mj.of_le (by simp)).contDiffAt
  have b : ContDiffAt ℝ 2 (d.toroidalScalar t) x :=
    r.contDiff.contDiffAt.mul (hq.comp (f := meridionalPoint) x (mj.of_le (by simp)).contDiffAt)
  have b₁ := b.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  have T : ContDiffAt ℝ 1 (fun p : E 2 => !₂[(d.eta t (meridionalPoint p)/p 0-d.a t (meridionalPoint p)*p 0)*d.toroidalScalar t p,
      -d.vz t (meridionalPoint p)*d.toroidalScalar t p]) x := by
    apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i
    · exact ((η.div rad hp).sub (a.mul rad)).mul b₁
    · exact vz.neg.mul b₁
  have w₁ := (hw.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)).comp (f := meridionalPoint) x (mj.of_le (by simp)).contDiffAt
  have dW (i : Fin 5) := (cartesian_partial_regular hw (m := 1) (by decide) i).comp (f := meridionalPoint) x (mj.of_le (by simp)).contDiffAt
  have B : ContDiffAt ℝ 1 (d.meridionalB t) x := by
    apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i
    · exact rad.neg.mul (dW 4)
    · exact ((contDiffAt_const (c := (2:ℝ))).mul w₁).add (rad.mul (dW 0))
  exact ⟨(η.smul (spatial_gradient_c1_at b)).add T,(rad.mul angular).smul B⟩

/-- The unparametrized normal-flux law is equivalent to the oriented
curve law on every classically regular physical cavity family. Both
individual fluxes are integrable and the capacities follow from geometry. -/
theorem PhysicalCavityParametrization.surface_faraday_iff {d : PhysicalData} {geo : Geometry d.conductor} {c : CavityFamily}
    (P : PhysicalCavityParametrization geo c) (vac : c.VacuumToroidalValues d) (hm : d.InteriorExtensionsAgree)
    (htr : d.TransmissionRegularity) (q : d.ToroidalPowerRegularity)
    (w : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ContDiffAt ℝ 2 (d.wInterior t) y)
    (coeff : ∀ t > (0:ℝ), ∀ y ∈ closure d.conductor5, ∀ f ∈ [d.eta t,d.a t,d.vz t,d.omega t], ContDiffAt ℝ 1 f y) :
    P.sections.SurfaceFaradayEquation (d := d) ↔ c.FaradayEquation d := by
  have both (j : Fin c.count) (t : ℝ) (ht : 0 < t) :=
    fun p (hp : p ∈ frontier (c.crossSection j)) => by
      have h := P.lifted_wall_point (d := d) j hp
      have hy := frontier_subset_closure h.2
      exact d.cavity_wall_fluxes_c1 h.1.ne' (w t ht _ hy) (q.spatial t ht _ hy) (coeff t ht _ hy)
  have flux (j : Fin c.count) {F : E 2 → E 2} (hF : ∀ p ∈ frontier (c.crossSection j), ContDiffAt ℝ 1 F p) :
      (∀ k, LoopFluxIntegrable F (c.curve j k)) ∧ c.boundaryFlux j F = (P.sections.area j).normalFlux F :=
    (P.oriented_boundary j).eq_normal_flux (P.sections.area j) ((P.sections.domains.cavity j).2.1.isCompact_closure.of_isClosed_subset
      isClosed_frontier frontier_subset_closure) (P.curves_on_wall j) hF
  constructor
  · intro h
    refine ⟨P.sections.finite_positive_capacities,?_⟩
    intro j t ht
    obtain ⟨a,A⟩ := flux j (fun p hp => (both j t ht p hp).1)
    obtain ⟨b,B⟩ := flux j (fun p hp => (both j t ht p hp).2)
    exact ⟨(P.amplitude_time_c1 vac htr hm q j ht).differentiableAt_one,fun i => ⟨a i,b i⟩,
      (h j t ht).trans (congrArg₂ (·+·) A.symm B.symm)⟩
  · intro h j t ht
    exact (h.2 j t ht).2.2.trans (congrArg₂ (·+·) (flux j (fun p hp => (both j t ht p hp).1)).2
      (flux j (fun p hp => (both j t ht p hp).2)).2)

end Cowling
