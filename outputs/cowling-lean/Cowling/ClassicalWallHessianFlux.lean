module

public import Cowling.ClassicalVacuumCoreGreen
public import Cowling.ClassicalCurrentTransmission

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The divergence of a scalar multiple of a Cartesian basis vector is the
corresponding spatial derivative of that scalar. -/
theorem cartesian_divergence_single {n : ℕ} {f : E n → ℝ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    divergence (fun y => f y • EuclideanSpace.single i (1:ℝ)) x = spatialPartial i f x := by
  rw [cartesian_divergence_smul hf (differentiableAt_const (EuclideanSpace.single i (1:ℝ)))]
  simp [divergence,spatialPartial,EuclideanSpace.inner_single_left,gradient]

/-- The derivative of a gradient inner product uses the two Hessian rows.
Symmetry of the second derivatives holds at the point of evaluation. -/
theorem cartesian_partial_gradient_pair {n : ℕ} {w f : E n → ℝ} {x : E n}
    (hw : ContDiffAt ℝ 2 w x) (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    spatialPartial i (fun y => inner ℝ (gradient w y) (gradient f y)) x =
      inner ℝ (gradient (spatialPartial i w) x) (gradient f x)+
      inner ℝ (gradient w x) (gradient (spatialPartial i f) x) := by
  simp only [inner_eq_dot]
  change spatialPartial i (fun y => ∑ j, spatialPartial j w y*spatialPartial j f y) x = _+_
  have a (j : Fin n) := (cartesian_partial_regular hw (m := 1) (by decide) j).differentiableAt_one
  have b (j : Fin n) := (cartesian_partial_regular hf (m := 1) (by decide) j).differentiableAt_one
  rw [cartesian_partial_sum (f := fun j y => spatialPartial j w y*spatialPartial j f y) (fun j => (a j).mul (b j))]
  simp only [cartesian_partial_mul (a _) (b _),dot,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change spatialPartial j w x*spatialPartial i (spatialPartial j f) x+
    spatialPartial j f x*spatialPartial i (spatialPartial j w) x = _+_
  rw [cartesian_mixed_partials_at hw i j,cartesian_mixed_partials_at hf i j]
  change _ = spatialPartial j (spatialPartial i w) x*spatialPartial j f x+
    spatialPartial j w x*spatialPartial j (spatialPartial i f) x
  ring

/-- This vector field pairs two gradients. Its normal trace on a wall uses
only the first derivatives, even when the second derivatives jump there. -/
def gradientPairFlux {n : ℕ} (w f : E n → ℝ) (i : Fin n) (x : E n) : E n :=
  (inner ℝ (gradient w x) (gradient f x)) • EuclideanSpace.single i 1-
    spatialPartial i f x • gradient w x

theorem gradient_pair_flux_regular {n : ℕ} {w f : E n → ℝ} (hw : ContDiff ℝ 2 w)
    (hf : ContDiff ℝ 2 f) (i : Fin n) : ContDiff ℝ 1 (gradientPairFlux w f i) :=
  (((cartesian_gradient_c1 hw).inner ℝ (cartesian_gradient_c1 hf)).smul contDiff_const).sub
    (((hf.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).smul (cartesian_gradient_c1 hw))

theorem gradient_pair_flux_compact {n : ℕ} (w : E n → ℝ) {f : E n → ℝ}
    (hk : HasCompactSupport f) (i : Fin n) : HasCompactSupport (gradientPairFlux w f i) := by
  apply hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal _ (isClosed_tsupport _))
  intro x hx
  by_contra h
  have g := image_eq_zero_of_notMem_tsupport (fun hz => h (cartesian_gradient_support f hz))
  exact hx (by simp [gradientPairFlux,g,spatialPartial,fderiv_of_notMem_tsupport ℝ h])

theorem gradient_pair_flux_divergence {n : ℕ} {w f : E n → ℝ} (hw : ContDiff ℝ 2 w)
    (hf : ContDiff ℝ 2 f) (i : Fin n) (x : E n) :
    divergence (gradientPairFlux w f i) x =
      inner ℝ (gradient (spatialPartial i w) x) (gradient f x)-spatialPartial i f x*laplacian w x := by
  have a := ((cartesian_gradient_c1 hw).inner ℝ (cartesian_gradient_c1 hf)).differentiable (by decide) x
  have b := (cartesian_partial_regular hf.contDiffAt (m := 1) (by decide) i).differentiableAt_one (x := x)
  have c := (cartesian_gradient_c1 hw).differentiable (by decide) x
  change divergence (fun y => _-_) x = _
  rw [cartesian_divergence_sub (v := fun y => inner ℝ (gradient w y) (gradient f y) • EuclideanSpace.single i 1) (w := fun y => spatialPartial i f y • gradient w y) (a.smul (differentiableAt_const _)) (b.smul c),
    cartesian_divergence_single a,cartesian_divergence_smul b c,
    cartesian_partial_gradient_pair hw.contDiffAt hf.contDiffAt]
  change _ = _-spatialPartial i f x*divergence (gradient w) x
  ring

/-- For a three-times differentiable interior potential, the same divergence
is also the divergence of its classical Hessian flux corrected by its Laplacian. -/
theorem interior_hessian_flux_divergence {n : ℕ} {w f : E n → ℝ} (hw : ContDiff ℝ 3 w)
    (hf : ContDiff ℝ 1 f) (i : Fin n) (x : E n) :
    divergence (fun y => f y • gradient (spatialPartial i w) y-
      (f y*laplacian w y) • EuclideanSpace.single i 1) x =
      inner ℝ (gradient (spatialPartial i w) x) (gradient f x)-spatialPartial i f x*laplacian w x := by
  have u : ContDiff ℝ 2 (spatialPartial i w) := (hw.fderiv_right (by decide)).clm_apply contDiff_const
  have g := (cartesian_gradient_c1 u).differentiable (by decide) x
  have z := (cartesian_laplacian_c1_at (x := x) hw.contDiffAt).differentiableAt_one
  have a := hf.differentiable (by decide) x
  rw [cartesian_divergence_sub (v := fun y => f y • gradient (spatialPartial i w) y) (w := fun y => (f y*laplacian w y) • EuclideanSpace.single i 1) (a.smul g) ((a.mul z).smul (differentiableAt_const _)),
    cartesian_divergence_single (f := fun y => f y*laplacian w y) (a.mul z),cartesian_divergence_smul a g,cartesian_partial_mul a z]
  change f x*laplacian (spatialPartial i w) x+_ - _ = _
  rw [cartesian_laplacian_partial hw.contDiffAt]
  ring

/-- The exterior weak Hessian flux is fixed by the interior Cauchy traces.
The identity is valid for all vacuum components and needs only second
spatial derivatives of the exterior potential up to their walls. -/
theorem ConductorWallArea.exterior_hessian_flux {n : ℕ} {G : Set (E n)} {wall : SmoothBoundary G}
    (A : ConductorWallArea G wall) (ho : IsOpen G) {v w f : E n → ℝ}
    (hv : ContDiff ℝ 3 v) (hw : ContDiff ℝ 2 w) (hf : ContDiff ℝ 2 f) (hk : HasCompactSupport f)
    (matchG : EqOn (gradient v) (gradient w) (frontier G)) (i : Fin n) :
    -(∫ x in (closure G)ᶜ, inner ℝ (gradient (spatialPartial i w) x) (gradient f x)-
      spatialPartial i f x*laplacian w x) =
      ∫ x, f x*(fderiv ℝ (spatialPartial i v) x (A.normal x)-laplacian v x*A.normal x i) ∂(A.measure : Measure (E n)) := by
  let Y (x : E n) := f x • gradient (spatialPartial i v) x-(f x*laplacian v x) • EuclideanSpace.single i 1
  have u : ContDiff ℝ 2 (spatialPartial i v) := (hv.fderiv_right (by decide)).clm_apply contDiff_const
  have z : ContDiff ℝ 1 (laplacian v) := contDiff_iff_contDiffAt.mpr (fun _ => cartesian_laplacian_c1_at hv.contDiffAt)
  have hr : ContDiff ℝ 1 Y := ((hf.of_le (by decide)).smul (cartesian_gradient_c1 u)).sub
    (((hf.of_le (by decide)).mul z).smul contDiff_const)
  have exterior := A.exterior_gauss ho (gradient_pair_flux_regular hw hf i) (gradient_pair_flux_compact w hk i)
  have same : (∫ x, inner ℝ (A.normal x) (gradientPairFlux w f i x) ∂(A.measure : Measure (E n))) =
      ∫ x, inner ℝ (A.normal x) (gradientPairFlux v f i x) ∂(A.measure : Measure (E n)) := by
    apply integral_congr_ae (A.carried.mono _)
    intro x hx
    simp only [gradientPairFlux,matchG hx]
  have interior := A.gauss (gradientPairFlux v f i) (gradient_pair_flux_regular (hv.of_le (by decide)) hf i)
  simp only [gradient_pair_flux_divergence hw hf] at exterior
  simp only [gradient_pair_flux_divergence (hv.of_le (by decide)) hf] at interior
  have other := A.gauss Y hr
  simp only [Y,interior_hessian_flux_divergence hv (hf.of_le (by decide))] at other
  refine exterior.trans (same.trans (interior.symm.trans (other.trans (integral_congr_ae (ae_of_all _ (fun x => ?_))))))
  dsimp only
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,EuclideanSpace.inner_single_right]
  have ip : inner ℝ (A.normal x) (gradient (spatialPartial i v) x) = fderiv ℝ (spatialPartial i v) x (A.normal x) := by
    rw [←cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply,real_inner_comm]
  rw [ip]; simp; ring

end Cowling
