module

public import Cowling.ClassicalWallHessian

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Linear control by a defining function bounds every first derivative of
a scalar with zero trace. The estimate uses the slope from inside the
conductor and includes tangent directions of a general smooth wall. -/
theorem RegularWallFunction.gradient_of_wall_bound {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    {u : E n → ℝ} {C : ℝ} (hC : 0 ≤ C) (wall : ∀ y ∈ frontier G, u y = 0)
    (bound : ∀ z ∈ G, |u z| ≤ C*|ρ.value z|) (y : ↥(frontier G)) (hu : ContDiffAt ℝ 1 u y) :
    ‖gradient u y‖ ≤ C*‖gradient ρ.value y‖ := by
  let A := fderiv ℝ ρ.value y
  let D := fderiv ℝ u y
  have hy := (ρ.wall y).mp y.property
  have hz := wall y y.property
  have one (v : E n) (hv : A v < 0) : |D v| ≤ C*|A v| := by
    let p (s : ℝ) := y.val+s • v
    have hp : HasDerivAt p v 0 := by simpa only [p,Pi.add_def,zero_add,one_smul] using
      (hasDerivAt_const (0:ℝ) y.val).add ((hasDerivAt_id' (0:ℝ)).smul_const v)
    have h₀ : p 0 = y := by simp only [p,zero_smul,add_zero]
    have hρ := (hasDerivAt_iff_tendsto_slope_left_right.mp
      ((ρ.smooth.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h₀.symm)).2
    have hdf := (hasDerivAt_iff_tendsto_slope_left_right.mp
      ((hu.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h₀.symm)).2
    have hn : ∀ᶠ s in 𝓝[>] (0:ℝ), slope (ρ.value ∘ p) 0 s < 0 := hρ.eventually_lt_const hv
    apply le_of_tendsto_of_tendsto hdf.abs (hρ.abs.const_mul C)
    filter_upwards [self_mem_nhdsWithin,hn] with s hs hneg
    have hs' : 0 < s := hs
    simp only [slope_def_field,Function.comp_apply,h₀,hy,hz,sub_zero] at hneg ⊢
    have hin := (ρ.inside _).mpr (by by_contra! hc; exact hneg.not_ge (div_nonneg hc hs'.le))
    rw [abs_div,abs_div,abs_of_pos hs',←mul_div_assoc]
    exact div_le_div_of_nonneg_right (bound _ hin) hs'.le
  have all (v : E n) : |D v| ≤ C*|A v| := by
    rcases lt_trichotomy (A v) 0 with h|h|h
    · exact one v h
    · have z := ρ.wall_tangent_derivative y hu
        (mem_of_superset self_mem_nhdsWithin (fun z hz => wall z hz)) h
      change D v = 0 at z
      simp [z,h]
    · have hh := one (-v) (by rw [map_neg]; linarith)
      simpa only [map_neg,abs_neg] using hh
  have h := all (gradient u y)
  change |fderiv ℝ u y (gradient u y)| ≤ C*|fderiv ℝ ρ.value y (gradient u y)| at h
  rw [←cartesian_gradient_dual,←cartesian_gradient_dual,InnerProductSpace.toDual_apply_apply,InnerProductSpace.toDual_apply_apply,
    real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
  have prod := h.trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) hC)
  by_cases hn : 0 < ‖gradient u y‖
  · exact (le_of_mul_le_mul_right (a := ‖gradient u y‖) (by simpa only [sq,mul_assoc] using prod) hn)
  · rw [show ‖gradient u y‖ = 0 from le_antisymm (le_of_not_gt hn) (norm_nonneg _)]
    exact mul_nonneg hC (norm_nonneg _)

/-- A smooth defining function on a bounded conductor has one Lipschitz
constant on its entire closure, even if the conductor is nonconvex. -/
theorem RegularWallFunction.lipschitz_on_closure {n : ℕ} {G : Set (E n)} (ρ : RegularWallFunction G)
    (hb : Bornology.IsBounded G) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ closure G, ∀ y ∈ closure G, |ρ.value x-ρ.value y| ≤ K*‖x-y‖ := by
  obtain ⟨R,hR,hr⟩ := hb.closure.exists_pos_norm_le
  let S := closedBall (0 : E n) R
  have cont := ρ.smooth.continuous_fderiv (by simp)
  obtain ⟨N,hN⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨|N|+1,by positivity,?_⟩
  have mem (x) (hx : x ∈ closure G) : x ∈ S := by simpa [S,mem_closedBall] using hr x hx
  intro x hx y hy
  exact (convex_closedBall (0 : E n) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ρ.smooth.differentiable (by simp) z) (fun z hz => (hN z hz).trans (by linarith only [le_abs_self N])) (mem y hy) (mem x hx)

end Cowling
