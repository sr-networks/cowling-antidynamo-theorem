module

public import Cowling.ClassicalCurrent
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Cowling

/-- At a twice continuously differentiable point the Cartesian sum used by
the induction equation equals the trace of the Hessian in any orthonormal basis. -/
theorem cartesian_laplacian_in_basis {n : ℕ} {u : E n → ℝ} {x : E n}
    (hu : ContDiffAt ℝ 2 u x) (b : OrthonormalBasis (Fin n) ℝ (E n)) :
    laplacian u x = ∑ i : Fin n, iteratedFDeriv ℝ 2 u x ![b i,b i] := by
  let a := EuclideanSpace.basisFun (Fin n) ℝ
  have hs := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u a) x
  have ht := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x
  have hd := (hu.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  refine Eq.trans ?_ (hs.symm.trans ht)
  apply Finset.sum_congr rfl
  intro i _
  let v : E n := EuclideanSpace.single i 1
  change fderiv ℝ (fun z => (fderiv ℝ u z) v) x v = iteratedFDeriv ℝ 2 u x ![a i,a i]
  simp only [a,EuclideanSpace.basisFun_apply,fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact bilinearIteratedFDerivTwo_eq_iteratedFDeriv (𝕜 := ℝ) u x v v

/-- Orthogonal changes of spatial coordinates preserve the Cartesian Laplacian. -/
theorem cartesian_laplacian_isometry {n : ℕ} (R : E n ≃ₗᵢ[ℝ] E n) {u : E n → ℝ} {x : E n}
    (hu : ContDiffAt ℝ 2 u (R x)) : laplacian (u ∘ R) x = laplacian u (R x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [cartesian_laplacian_in_basis (hu.comp x R.contDiff.contDiffAt) b,cartesian_laplacian_in_basis hu (b.map R)]
  have hh := R.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ (mem_univ (R x)) 2
  simp only [preimage_univ,iteratedFDerivWithin_univ] at hh
  apply Finset.sum_congr rfl
  intro i _
  rw [show iteratedFDeriv ℝ 2 (u ∘ R) x = _ from hh]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,OrthonormalBasis.map_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem lifted_norm_sq (x : E 5) : ‖x‖^2 = rhoSquared5 x+(x 4)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_castSucc]
  rfl

/-- Reflection across the perpendicular bisector of two points of equal lifted
radius and height maps one to the other and fixes the vertical coordinate. -/
theorem lifted_radius_isometry {x y : E 5} (hr : rhoSquared5 x = rhoSquared5 y) (hz : x 4 = y 4) :
    ∃ R : E 5 ≃ₗᵢ[ℝ] E 5, R x = y ∧ ∀ v, rhoSquared5 (R v) = rhoSquared5 v ∧ (R v) 4 = v 4 := by
  have hn : ‖x‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [lifted_norm_sq,lifted_norm_sq,hr,hz]
  let R := (ℝ ∙ (x-y))ᗮ.reflection
  refine ⟨R,Submodule.reflection_sub hn,?_⟩
  let e : E 5 := EuclideanSpace.single 4 1
  have he : R e = e := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [e,EuclideanSpace.inner_single_left,hz]
  intro v
  have h4 : (R v) 4 = v 4 := by
    have h := R.inner_map_map e v
    rw [he] at h
    simpa only [e,EuclideanSpace.inner_single_left,map_one,one_mul] using h
  refine ⟨?_,h4⟩
  have h := congrArg (fun s : ℝ => s^2) (R.norm_map v)
  change ‖R v‖^2 = ‖v‖^2 at h
  rw [lifted_norm_sq,lifted_norm_sq,h4] at h
  exact add_right_cancel h

/-- At points of equal lifted radius and height in the conductor, the lifted
poloidal Laplacian takes the same value. Only local second-order regularity is used. -/
theorem lifted_laplacian_invariant {u : E 5 → ℝ} (hs : Axisymmetric5 u) {x y : E 5}
    (hy : ContDiffAt ℝ 2 u y) (hr : rhoSquared5 x = rhoSquared5 y) (hz : x 4 = y 4) :
    laplacian u x = laplacian u y := by
  obtain ⟨R,hxy,hR⟩ := lifted_radius_isometry hr hz
  have he : u ∘ R = u := funext (fun v => hs (R v) v (hR v).1 (hR v).2)
  obtain h := cartesian_laplacian_isometry R (x := x) (u := u) (hxy ▸ hy)
  rwa [he,hxy] at h

end Cowling
