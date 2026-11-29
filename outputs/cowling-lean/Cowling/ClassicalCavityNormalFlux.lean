module

public import Cowling.ClassicalCavityArea
public import Cowling.ClassicalRigidRotation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- A twice continuously differentiable scalar has a continuously
differentiable Cartesian gradient in every finite spatial dimension. -/
theorem spatial_gradient_c1_at {n : ℕ} {f : E n → ℝ} {x : E n} (h : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (gradient f) x :=
  (contDiffAt_piLp 2).2 (fun i => cartesian_partial_regular h (by decide) i)

/-- The signed surface flux of a continuous wall vector is a genuine
integral over the compact physical interface. -/
theorem ConductorWallArea.flux_integrable {D : Set (E 2)} {hw : SmoothBoundary D}
    (A : ConductorWallArea D hw) (K : IsCompact (frontier D)) {F : E 2 → E 2}
    (cont : ContinuousOn F (frontier D)) :
    Integrable (fun x => inner ℝ (A.normal x) (F x)) (A.measure : Measure (E 2)) := by
  have on : IntegrableOn (fun x => inner ℝ (A.normal x) (F x)) (frontier D) (A.measure : Measure (E 2)) :=
    (A.normal_continuous.continuousOn.inner cont).integrableOn_compact K
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem A.carried] at on

theorem ConductorWallArea.normalFlux_congr {D : Set (E 2)} {hw : SmoothBoundary D}
    (A : ConductorWallArea D hw) {F H : E 2 → E 2} (he : EqOn F H (frontier D)) :
    A.normalFlux F = A.normalFlux H :=
  integral_congr_ae (A.carried.mono (fun y hy => congrArg (fun v => inner ℝ (A.normal y) v) (he hy)))

/-- Any two outward area measures satisfying Gauss–Green assign the same
signed flux to a field with a continuously differentiable wall trace. -/
theorem ConductorWallArea.normalFlux_unique {D : Set (E 2)} {hw : SmoothBoundary D}
    (A B : ConductorWallArea D hw) (K : IsCompact (frontier D)) {F : E 2 → E 2}
    (hr : ∀ p ∈ frontier D, ContDiffAt ℝ 1 F p) : A.normalFlux F = B.normalFlux F := by
  obtain ⟨w,hw',eq⟩ := cavity_wall_lift K hr
  exact (A.normalFlux_congr eq.symm).trans ((A.gauss w hw').symm.trans ((B.gauss w hw').trans (B.normalFlux_congr eq)))

/-- On an oriented physical boundary, the parametrized line integral of
a one-sided field equals the signed normal integral on the actual wall. -/
theorem RepresentsCavityBoundary.eq_normal_flux {D : Set (E 2)} {hw : SmoothBoundary D}
    (A : ConductorWallArea D hw) (K : IsCompact (frontier D)) {n : ℕ} {γ : Fin n → ℝ → E 2}
    (rep : RepresentsCavityBoundary D γ) (onWall : ∀ k s, s ∈ Icc (0:ℝ) 1 → γ k s ∈ frontier D)
    {F : E 2 → E 2} (reg : ∀ p ∈ frontier D, ContDiffAt ℝ 1 F p) :
    (∀ k, LoopFluxIntegrable F (γ k)) ∧ (∑ k, loopFlux F (γ k)) = A.normalFlux F := by
  obtain ⟨w,hw',eq⟩ := cavity_wall_lift K reg
  let e (x : E 2) := -cavityRotation (w x)
  have he : ContDiff ℝ 1 e := (cavityRotation.contDiff.comp hw').neg
  have rot (x) : cavityRotation (e x) = w x := by
    ext i
    fin_cases i <;> simp [e,cavity_rotation_apply]
  have line (i) : loopFluxIntegrand F (γ i) =ᵐ[volume.restrict (Icc (0:ℝ) 1)] cavityLine e (γ i) := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with s hs
    unfold loopFluxIntegrand cavityLine
    rw [←eq (onWall i s hs)]
    simp [e,cavity_rotation_apply]
    ring
  obtain ⟨hi,green⟩ := rep e he
  refine ⟨fun i => (hi i).congr (line i).symm,?_⟩
  calc (∑ i, loopFlux F (γ i)) = ∑ i, ∫ s in Icc (0:ℝ) 1, cavityLine e (γ i) s :=
         Finset.sum_congr rfl (fun i _ => integral_congr_ae (line i))
       _ = ∫ x in D, cavityPlanarCurl e x := green.symm
       _ = A.normalFlux (fun x => cavityRotation (e x)) := A.curl_eq_normal_flux he
       _ = A.normalFlux F := A.normalFlux_congr (fun x hx => (rot x).trans (eq hx))

/-- An exact differential of a twice continuously differentiable local
potential has zero period on each closed cavity boundary separately. -/
theorem ConductorWallArea.exact_flux_zero {D : Set (E 2)} {hw : SmoothBoundary D} (A : ConductorWallArea D hw)
    (K : IsCompact (frontier D)) {f : E 2 → ℝ} (hf : ∀ p ∈ frontier D, ContDiffAt ℝ 2 f p) :
    A.normalFlux (fun p => cavityRotation (gradient f p)) = 0 := by
  obtain ⟨g,hg,agree⟩ := compact_smooth_side_representative (S := univ) K
    (fun p hp => (show SmoothSideAt 2 f univ p from ⟨f,hf p hp,EventuallyEq.rfl⟩))
  have gg : ContDiff ℝ 1 (gradient g) := contDiff_iff_contDiffAt.mpr (fun _ => spatial_gradient_c1_at hg.contDiffAt)
  have eq : EqOn (fun p => cavityRotation (gradient f p)) (fun p => cavityRotation (gradient g p)) (frontier D) := by
    intro p hp
    have H : fderiv ℝ g p = fderiv ℝ f p := (show g =ᶠ[𝓝 p] f by simpa using agree p hp).fderiv_eq
    simp only [gradient,spatialPartial,H]
  rw [A.normalFlux_congr eq,←A.curl_eq_normal_flux gg]
  have H (p : E 2) : cavityPlanarCurl (gradient g) p = 0 := sub_eq_zero.mpr (cartesian_mixed_partials_at hg.contDiffAt 0 1)
  simp only [H,integral_zero]

end Cowling
