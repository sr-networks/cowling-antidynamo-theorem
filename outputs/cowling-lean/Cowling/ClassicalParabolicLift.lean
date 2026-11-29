module

public import Cowling.ClassicalParabolicWallGradient

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- This finite sum extends prescribed scalar boundary amplitudes using fixed
spatial profiles. -/
def wallModeSum {n : ℕ} (ψ : Fin n → E 5 → ℝ) (d : Fin n → ℝ) (x : E 5) := ∑ j, d j*ψ j x

theorem wall_mode_sum_spatial {n : ℕ} {ψ : Fin n → E 5 → ℝ} (hr : ∀ j, ContDiff ℝ ∞ (ψ j))
    (d : Fin n → ℝ) (x : E 5) : ContDiff ℝ ∞ (wallModeSum ψ d) ∧
      gradient (wallModeSum ψ d) x = ∑ j, d j • gradient (ψ j) x ∧
      laplacian (wallModeSum ψ d) x = ∑ j, d j*laplacian (ψ j) x := by
  refine ⟨ContDiff.sum (fun j _ => contDiff_const.mul (hr j)),?_,?_⟩
  · apply (InnerProductSpace.toDual ℝ (E 5)).injective
    rw [cartesian_gradient_dual,map_sum]
    change fderiv ℝ (fun p => ∑ j, d j*ψ j p) x = _
    rw [fderiv_fun_sum (fun j _ => ((hr j).differentiable (by simp) x).const_mul (d j))]
    exact Finset.sum_congr rfl (fun j _ => by rw [fderiv_const_mul ((hr j).differentiable (by simp) x),map_smul,cartesian_gradient_dual])
  · change laplacian (fun y => ∑ j, d j*ψ j y) x = _
    rw [cartesian_laplacian_sum (f := fun j y => d j*ψ j y) (fun j => contDiffAt_const.mul ((hr j).contDiffAt.of_le (by simp)))]
    exact Finset.sum_congr rfl (fun j _ => cartesian_laplacian_const_mul ((hr j).contDiffAt.of_le (by simp)) (d j))

/-- One geometry-dependent constant bounds the value, gradient and Laplacian
of every finite linear combination of the wall profiles on a compact set. -/
theorem compact_wall_mode_bounds {n : ℕ} {ψ : Fin n → E 5 → ℝ} (hr : ∀ j, ContDiff ℝ ∞ (ψ j))
    {K : Set (E 5)} (hK : IsCompact K) : ∃ H : ℝ, 1 ≤ H ∧ ∀ {D : ℝ}, 0 ≤ D → ∀ d : Fin n → ℝ,
      (∀ j, |d j| ≤ D) → ∀ x ∈ K, |wallModeSum ψ d x| ≤ H*D ∧ ‖gradient (wallModeSum ψ d) x‖ ≤ H*D ∧
        |laplacian (wallModeSum ψ d) x| ≤ H*D := by
  let F := fun j x => |ψ j x|+‖gradient (ψ j) x‖+|laplacian (ψ j) x|
  have fc (j) : Continuous (F j) :=
    ((hr j).continuous.abs.add (cartesian_gradient_smooth (hr j)).continuous.norm).add
      ((continuous_iff_continuousAt.mpr (fun _ => lifted_laplacian_continuousAt ((hr j).contDiffAt.of_le (by simp)))).abs)
  choose L hL using fun j => hK.exists_bound_of_continuousOn (fc j).continuousOn
  let H := 1+∑ j, |L j|
  have hH : 1 ≤ H := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  refine ⟨H,hH,?_⟩
  intro D hD d hd x hx
  have jets (j) : |ψ j x| ≤ |L j| ∧ ‖gradient (ψ j) x‖ ≤ |L j| ∧ |laplacian (ψ j) x| ≤ |L j| := by
    have h : F j x ≤ |L j| := ((le_abs_self _).trans (hL j x hx)).trans (le_abs_self _)
    dsimp only [F] at h
    exact ⟨by linarith only [h,norm_nonneg (gradient (ψ j) x),abs_nonneg (laplacian (ψ j) x)],
      by linarith only [h,abs_nonneg (ψ j x),abs_nonneg (laplacian (ψ j) x)],
      by linarith only [h,abs_nonneg (ψ j x),norm_nonneg (gradient (ψ j) x)]⟩
  have sum (g : Fin n → ℝ) (hg : ∀ j, g j ≤ |L j| * D) : ∑ j, g j ≤ H*D :=
    (Finset.sum_le_sum (fun j _ => hg j)).trans ((Finset.sum_mul ..).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hD))
  have prod (j) {s : ℝ} (hs : 0 ≤ s) (hb : s ≤ |L j|) : |d j| * s ≤ |L j| * D :=
    (mul_le_mul (hd j) hb hs hD).trans_eq (mul_comm ..)
  rw [(wall_mode_sum_spatial hr d x).2.1,(wall_mode_sum_spatial hr d x).2.2]
  refine ⟨(Finset.abs_sum_le_sum_abs _ _).trans (sum _ (fun j => ?_)),
    (norm_sum_le ..).trans (sum _ (fun j => ?_)),(Finset.abs_sum_le_sum_abs _ _).trans (sum _ (fun j => ?_))⟩
  · rw [abs_mul]; exact prod j (abs_nonneg _) (jets j).1
  · rw [norm_smul,Real.norm_eq_abs]; exact prod j (norm_nonneg _) (jets j).2.1
  · rw [abs_mul]; exact prod j (abs_nonneg _) (jets j).2.2

/-- The time derivative of a wall lifting is the same finite sum with the
time derivatives of its amplitudes. -/
theorem wall_mode_sum_time {n : ℕ} (ψ : Fin n → E 5 → ℝ) {d : ℝ → Fin n → ℝ} {t : ℝ}
    (hd : ∀ j, DifferentiableAt ℝ (fun s => d s j) t) (x : E 5) :
    HasDerivAt (fun s => wallModeSum ψ (d s) x) (wallModeSum ψ (fun j => deriv (fun s => d s j) t) x) t :=
  HasDerivAt.fun_sum (fun j _ => ((hd j).hasDerivAt.mul_const (ψ j x)))

end Cowling
