module

public import Cowling.ClassicalVacuumGreen
public import Cowling.ClassicalLaplacianEquation
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Classical Convolution
namespace Cowling

/-- Spatial convolution with a compact scalar kernel smooths a vacuum
potential while retaining its distributional equation off the kernel support. -/
def vacuumSmooth (u κ : E 5 → ℝ) : E 5 → ℝ := convolution u κ (ContinuousLinearMap.mul ℝ ℝ) volume

theorem vacuum_smooth_regular {u κ : E 5 → ℝ} (hu : LocallyIntegrable u volume) (hκ : ContDiff ℝ ∞ κ)
    (hk : HasCompactSupport κ) : ContDiff ℝ ∞ (vacuumSmooth u κ) := hk.contDiff_convolution_right _ hu hκ

theorem vacuum_smooth_partial {u κ : E 5 → ℝ} (hu : LocallyIntegrable u volume) (hκ : ContDiff ℝ 1 κ)
    (hk : HasCompactSupport κ) (i : Fin 5) :
    spatialPartial i (vacuumSmooth u κ) = vacuumSmooth u (spatialPartial i κ) := by
  funext x
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h := (hk.hasFDerivAt_convolution_right L hu hκ x).fderiv
  change (fderiv ℝ (convolution u κ L volume) x) (EuclideanSpace.single i 1) = _
  rw [h,convolution_precompR_apply L hu (hk.fderiv ℝ) (hκ.continuous_fderiv (by decide))]
  rfl

/-- Reflection of a smooth kernel around a spatial point gives a test with
the same Laplacian at the reflected point. -/
theorem reflected_kernel_derivatives {κ : E 5 → ℝ} (hκ : ContDiff ℝ ∞ κ) (x : E 5) :
    (∀ i, spatialPartial i (fun y => κ (x-y)) = fun y => -spatialPartial i κ (x-y)) ∧
    laplacian (fun y => κ (x-y)) = fun y => laplacian κ (x-y) := by
  have line {g : E 5 → ℝ} (hg : Differentiable ℝ g) (i : Fin 5) (y : E 5) :
      spatialPartial i (fun z => g (x-z)) y = -spatialPartial i g (x-y) := by
    have h := ((hg (x-y)).hasFDerivAt.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).fderiv
    change fderiv ℝ (fun z => g (x-z)) y = _ at h
    simp [spatialPartial,h]
  have p (i : Fin 5) := funext (line (hκ.differentiable (by simp)) i)
  refine ⟨p,?_⟩
  funext y
  apply Finset.sum_congr rfl
  intro i _
  rw [p]
  have hp : Differentiable ℝ (spatialPartial i κ) := fun z =>
    (cartesian_partial_regular hκ.contDiffAt (m := 1) (by simp) i).differentiableAt_one
  have eq : spatialPartial i (fun z => -spatialPartial i κ (x-z)) y =
      -spatialPartial i (fun z => spatialPartial i κ (x-z)) y := by
    simp only [spatialPartial,fderiv_fun_neg,neg_apply]
  rw [eq,line hp,neg_neg]

/-- The gradient of a smoothed weak Dirichlet extension is the convolution
of its actual variational gradient with the identical kernel. -/
theorem VacuumEnergyExtension.smooth_gradient {D f u J} (h : VacuumEnergyExtension D f u J)
    {κ : E 5 → ℝ} (hκ : ContDiff ℝ ∞ κ) (hk : HasCompactSupport κ) (x : E 5) (i : Fin 5) :
    spatialPartial i (vacuumSmooth u κ) x = ∫ y, κ (x-y)*J y i := by
  let τ : E 5 ≃ₜ E 5 := ⟨⟨fun y => x-y,fun y => x-y,sub_sub_cancel x,sub_sub_cancel x⟩,
    continuous_const.sub continuous_id,continuous_const.sub continuous_id⟩
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤ :=
    ⟨fun y => κ (x-y),hκ.comp (contDiff_const.sub contDiff_id),hk.comp_homeomorph τ,subset_univ _⟩
  have H := h.weak_gradient ψ i
  have eq : spatialPartial i (ψ : E 5 → ℝ) = fun y => -spatialPartial i κ (x-y) := (reflected_kernel_derivatives hκ x).1 i
  rw [eq] at H
  simp only [mul_neg,integral_neg,neg_inj] at H
  rw [vacuum_smooth_partial ((Lp.memLp u).locallyIntegrable (Fact.out : 1 ≤ VacuumPotentialExponent)) (hκ.of_le (by simp)) hk i]
  change (∫ y, u y*spatialPartial i κ (x-y)) = _
  exact H.trans (integral_congr_ae (ae_of_all _ (fun y => mul_comm (J y i) (κ (x-y)))))

/-- Mollification of the variational potential is harmonic at each point
whose translated kernel support lies in the open vacuum. -/
theorem VacuumEnergyExtension.smooth_harmonic {D f u J} (h : VacuumEnergyExtension D f u J)
    {κ : E 5 → ℝ} (hκ : ContDiff ℝ ∞ κ) (hk : HasCompactSupport κ) (x : E 5)
    (hs : tsupport (fun y => κ (x-y)) ⊆ D) : laplacian (vacuumSmooth u κ) x = 0 := by
  let τ : E 5 ≃ₜ E 5 := ⟨⟨fun y => x-y,fun y => x-y,sub_sub_cancel x,sub_sub_cancel x⟩,
    continuous_const.sub continuous_id,continuous_const.sub continuous_id⟩
  let ψ : TestFunction D ℝ ⊤ := ⟨fun y => κ (x-y),hκ.comp (contDiff_const.sub contDiff_id),hk.comp_homeomorph τ,hs⟩
  have H := h.distributional_laplacian ψ
  change (∫ y, u y*laplacian (fun z => κ (x-z)) y) = 0 at H
  rw [(reflected_kernel_derivatives hκ x).2] at H
  have hu := (Lp.memLp u).locallyIntegrable (Fact.out : 1 ≤ VacuumPotentialExponent)
  have dif (i : Fin 5) : ContDiff ℝ ∞ (spatialPartial i κ) := (hκ.fderiv_right (by simp)).clm_apply contDiff_const
  have cp (i : Fin 5) : HasCompactSupport (spatialPartial i κ) := hk.fderiv_apply ℝ (EuclideanSpace.single i 1)
  have each (i : Fin 5) : Integrable (fun y => u y*spatialPartial i (spatialPartial i κ) (x-y)) :=
    ((cp i).fderiv_apply ℝ (EuclideanSpace.single i 1)).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hu
      (((dif i).continuous_fderiv (by simp)).clm_apply continuous_const) x
  calc
    laplacian (vacuumSmooth u κ) x = ∑ i, ∫ y, u y*spatialPartial i (spatialPartial i κ) (x-y) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [vacuum_smooth_partial hu (hκ.of_le (by simp)) hk,vacuum_smooth_partial hu ((dif i).of_le (by simp)) (cp i)]
      rfl
    _ = ∫ y, u y*laplacian κ (x-y) := by simp only [laplacian,Finset.mul_sum,integral_finsetSum _ (fun i _ => each i)]
    _ = 0 := H

end Cowling
