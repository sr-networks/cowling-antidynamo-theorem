module

public import Cowling.ClassicalGeometricVacuum
public import Cowling.ClassicalWallExtension
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff Classical Convolution
namespace Cowling
open Weak

/-- A function that is continuously differentiable near a compact set
admits smooth scalar approximants with uniformly close first derivatives
there. The approximating vector fields are actual gradients. -/
theorem compact_c1_derivative_approximation {n : ℕ} {K : Set (E n)} (hK : IsCompact K) {f : E n → ℝ}
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E n → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ ε := by
  obtain ⟨h,hr,he⟩ := compact_smooth_side_representative (S := univ) hK
    (fun x hx => (show SmoothSideAt 1 f univ x from ⟨f,hf x hx,EventuallyEq.rfl⟩))
  obtain ⟨R,hR,bound⟩ := hK.isBounded.exists_pos_norm_le
  let cut : ContDiffBump (0 : E n) := ⟨R+1,R+2,by linarith,by linarith⟩
  let F := fun x => cut x*h x
  have hF : ContDiff ℝ 1 F := cut.contDiff.mul hr
  have hcomp : HasCompactSupport F := cut.hasCompactSupport.mul_right
  have hgrad := hF.continuous_fderiv (by decide)
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp ((hcomp.fderiv ℝ).uniformContinuous_of_continuous hgrad) ε hε
  let β : ContDiffBump (0 : E n) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let g := β.normed volume ⋆[L,volume] F
  have hg : ContDiff ℝ ∞ g := β.hasCompactSupport_normed.contDiff_convolution_left L β.contDiff_normed hF.continuous.locallyIntegrable
  refine ⟨g,hg,?_⟩
  intro x hx
  have hball : x ∈ ball (0 : E n) (R+1) := by rw [mem_ball,dist_zero_right]; linarith only [bound x hx]
  have near : F =ᶠ[𝓝 x] f := by
    have nh : h =ᶠ[𝓝 x] f := by simpa only [nhdsWithin_univ] using he x hx
    filter_upwards [nh,isOpen_ball.mem_nhds hball] with y hy hyb
    change cut y*h y = f y
    rw [cut.one_of_mem_closedBall (ball_subset_closedBall hyb),one_mul,hy]
  have dg := (hcomp.hasFDerivAt_convolution_right L ((show ContDiff ℝ ∞ (β.normed volume) from β.contDiff_normed).continuous.locallyIntegrable (μ := volume)) hF x).fderiv
  have equal : L.precompR (E n) = (lsmul ℝ ℝ : ℝ →L[ℝ] (E n →L[ℝ] ℝ) →L[ℝ] (E n →L[ℝ] ℝ)) := by ext a b; rfl
  rw [equal] at dg
  change ‖fderiv ℝ g x-fderiv ℝ f x‖ ≤ ε
  rw [←near.fderiv_eq,show fderiv ℝ g x = _ from dg,←dist_eq_norm]
  exact β.dist_normed_convolution_le hgrad.aestronglyMeasurable (fun z hz => (hmod (show dist z x < δ from hz)).le)

/-- The sum of absolute coordinate speeds is integrable on each represented
wall curve. This follows by testing the geometry with the constant coordinate
one-forms and allows estimates even for a redundant parametrization. -/
def cavityCurveSpeed (γ : ℝ → E 2) (s : ℝ) : ℝ :=
  |deriv (fun z => γ z 0) s|+|deriv (fun z => γ z 1) s|

theorem RepresentsCavityBoundary.speed_integrable {D : Set (E 2)} {n : ℕ} {γ : Fin n → ℝ → E 2}
    (geo : RepresentsCavityBoundary D γ) (k : Fin n) : IntegrableOn (cavityCurveSpeed (γ k)) (Icc (0:ℝ) 1) := by
  have h₀ := (geo (fun _ => !₂[1,0]) contDiff_const).1 k
  have h₁ := (geo (fun _ => !₂[0,1]) contDiff_const).1 k
  change Integrable (fun s => |deriv (fun z => γ k z 0) s|+|deriv (fun z => γ k z 1) s|) _
  simpa [cavityLine,Pi.add_def] using h₀.abs.add h₁.abs

/-- The oriented circulation of the gradient of any smooth potential is zero
on the complete boundary of a represented cavity section. -/
theorem RepresentsCavityBoundary.smooth_potential_period {D : Set (E 2)} {n : ℕ} {γ : Fin n → ℝ → E 2}
    (geo : RepresentsCavityBoundary D γ) {f : E 2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∀ k, IntegrableOn (cavityLine (gradient f) (γ k)) (Icc (0:ℝ) 1)) ∧
      ∑ k, (∫ s in Icc (0:ℝ) 1, cavityLine (gradient f) (γ k) s) = 0 := by
  obtain ⟨hi,stokes⟩ := geo (gradient f) ((cartesian_gradient_smooth hf).of_le (by simp))
  have eq (x : E 2) : cavityPlanarCurl (gradient f) x = 0 := by
    change spatialPartial 0 (spatialPartial 1 f) x-spatialPartial 1 (spatialPartial 0 f) x = 0
    exact sub_eq_zero.mpr (cartesian_mixed_partials_at (hf.contDiffAt.of_le (by simp)) 0 1)
  exact ⟨hi,stokes.symm.trans (by simp only [eq,integral_zero])⟩

end Cowling
