module

public import Cowling.ClassicalParabolicComparison
public import Cowling.ClassicalPowerGreen
public import Cowling.ClassicalVacuumVolumeCollar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- This quadratic is zero at the wall and equals the collar width at its
inner edge. Its negative second derivative provides the barrier's diffusion. -/
def innerCollarPolynomial (δ s : ℝ) : ℝ := -2*s-s^2/δ

theorem inner_collar_polynomial_bounds {δ s : ℝ} (hd : 0 < δ) (hs : s ∈ Icc (-δ) 0) :
    0 ≤ innerCollarPolynomial δ s ∧ innerCollarPolynomial δ s ≤ 2*|s| ∧ |-2-2*s/δ| ≤ 2 := by
  have h₁ : 0 ≤ s^2/δ := div_nonneg (sq_nonneg _) hd.le
  have h₂ : s^2/δ ≤ -s := (div_le_iff₀ hd).mpr (by nlinarith only [mul_nonneg (neg_nonneg.mpr hs.2) (show 0 ≤ δ+s by linarith only [hs.1])])
  have h₃ : -2 ≤ 2*s/δ := (le_div_iff₀ hd).mpr (by linarith only [hs.1])
  have h₄ : 2*s/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hs.2]) hd.le
  rw [innerCollarPolynomial,abs_of_nonpos hs.2,abs_le]
  exact ⟨by linarith only [hs.2,h₂],by linarith only [h₁],by linarith only [h₄],by linarith only [h₃]⟩

theorem inner_collar_polynomial_jet {G : Set (E 5)} (ρ : RegularWallFunction G) (δ : ℝ) (x : E 5) :
    let H := innerCollarPolynomial δ ∘ ρ.value
    let m := -2-2*ρ.value x/δ
    gradient H x = m • gradient ρ.value x ∧
      laplacian H x = (-2/δ)*‖gradient ρ.value x‖^2+m*laplacian ρ.value x := by
  let d := fun s : ℝ => -2-2*s/δ
  have hd (s : ℝ) : HasDerivAt (innerCollarPolynomial δ) (d s) s := by
    exact (((hasDerivAt_id' s).const_mul (-2:ℝ)).sub (((hasDerivAt_id' s).pow 2).div_const δ)).congr_deriv (by dsimp only [d]; ring)
  have hdd (s : ℝ) : HasDerivAt d (-2/δ) s := by
    exact ((hasDerivAt_const s (-2:ℝ)).sub (((hasDerivAt_id' s).const_mul 2).div_const δ)).congr_deriv (by ring)
  exact ⟨cartesian_gradient_scalar_chain (ρ.smooth.differentiable (by simp) x) (hd _),
    cartesian_laplacian_scalar_comp (ρ.smooth.contDiffAt.of_le (by simp)) hd (hdd _)⟩

/-- On every sufficiently narrow inner collar the quadratic defining-function
barrier has a strictly negative elliptic operator, uniformly over the
allowed diffusivities and drifts. The loss grows as the reciprocal width. -/
theorem RegularWallFunction.parabolic_barrier {G : Set (E 5)} (ρ : RegularWallFunction G)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) {α A B : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ δ₀ c : ℝ, 0 < δ₀ ∧ 0 < c ∧ ∀ δ ∈ Ioc (0:ℝ) δ₀, ∀ x ∈ closure G, -δ ≤ ρ.value x →
      ∀ η ∈ Icc α A, ∀ v : E 5, ‖v‖ ≤ B →
        let H := innerCollarPolynomial δ ∘ ρ.value
        η*laplacian H x+inner ℝ v (gradient H x) ≤ -c/δ := by
  obtain ⟨m,hm,collar⟩ := ρ.gradient_collar hb
  have hcΔ : Continuous (laplacian ρ.value) := continuous_iff_continuousAt.mpr
    (fun _ => lifted_laplacian_continuousAt (ρ.smooth.contDiffAt.of_le (by simp)))
  obtain ⟨D,hD⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hcΔ.continuousOn
  obtain ⟨N,hN⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (cartesian_gradient_smooth ρ.smooth).continuous.continuousOn
  let c := α*m^2
  let lower := 2*(A*|D|+B*|N|)
  have hc : 0 < c := mul_pos hα (sq_pos_of_pos hm)
  have hl : 0 ≤ lower := by dsimp only [lower]; positivity
  have hden : 0 < 1+lower := by linarith
  refine ⟨min m (c/(1+lower)),c,lt_min hm (div_pos hc hden),hc,?_⟩
  intro δ hδ x hx hs η hη v hv H
  have hd := hδ.1
  have hneg := (ρ.closed_inside ho x).mp hx
  have grad := collar x hx (by rw [abs_of_nonpos hneg]; linarith only [hs,hδ.2.trans (min_le_left ..)])
  have hscale := (le_div_iff₀ hden).mp (hδ.2.trans (min_le_right ..))
  have budget : lower ≤ c/δ := (le_div_iff₀ hd).mpr (by linarith only [show δ+lower*δ ≤ c by linarith only [show δ*(1+lower) ≤ c from hscale],hd])
  let d := -2-2*ρ.value x/δ
  have slope : |d| ≤ 2 := (inner_collar_polynomial_bounds hd ⟨hs,hneg⟩).2.2
  have hmain : c ≤ η*‖gradient ρ.value x‖^2 := mul_le_mul hη.1 ((sq_le_sq₀ hm.le (norm_nonneg _)).mpr grad)
    (sq_nonneg _) (hα.le.trans hη.1)
  have main := mul_le_mul_of_nonneg_left hmain (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hd.le)
  have slopeWork : η*(d*laplacian ρ.value x) ≤ η*(2*|D|) := by
    apply mul_le_mul_of_nonneg_left _ (hα.le.trans hη.1)
    exact (le_abs_self _).trans ((abs_mul ..).le.trans (mul_le_mul slope ((hD x hx).trans (le_abs_self D)) (abs_nonneg _) (by norm_num)))
  have geomWork := slopeWork.trans (mul_le_mul_of_nonneg_right hη.2 (by positivity : 0 ≤ 2*|D|))
  have drift : inner ℝ v (d • gradient ρ.value x) ≤ B*(2*|N|) := by
    apply (real_inner_le_norm ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hv (mul_le_mul slope ((hN x hx).trans (le_abs_self N)) (norm_nonneg _) (by norm_num)) (by positivity) hB
  obtain ⟨hj,hL⟩ := inner_collar_polynomial_jet ρ δ x
  change gradient H x = d • gradient ρ.value x at hj
  change laplacian H x = (-2/δ)*‖gradient ρ.value x‖^2+d*laplacian ρ.value x at hL
  rw [hj,hL]
  dsimp only [lower] at budget
  simp only [div_eq_mul_inv] at main budget ⊢
  ring_nf at main geomWork drift budget ⊢
  linarith only [main,geomWork,drift,budget]

end Cowling
