module

public import Cowling.ClassicalWallTraceInequality
public import Mathlib.Analysis.InnerProductSpace.NormPow

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The mixed power in the derivative of a norm power is dominated by the
sum of the two pure powers, also at a zero of the field. -/
theorem wall_mixed_power_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 2 ≤ p) :
    a^(p-1)*b ≤ a^p+b^p := by
  have he {z : ℝ} (hz : 0 ≤ z) : z^(p-1)*z = z^p := by
    simpa only [sub_add_cancel] using (Real.rpow_add_one' hz (by linarith : p-1+1 ≠ 0) (y := p-1)).symm
  rcases le_total b a with h|h
  · exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha _)).trans ((he ha).symm ▸ le_add_of_nonneg_right (Real.rpow_nonneg hb p))
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha h (by linarith : 0 ≤ p-1)) hb).trans
      ((he hb).symm ▸ le_add_of_nonneg_left (Real.rpow_nonneg ha p))

/-- The same trace constant works for every real exponent at least two and
every continuously differentiable scalar or Hilbert-valued field. Both
the bulk norm and the surface norm use the ordinary power integrals. -/
theorem ConductorWallArea.uniform_power_trace {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G}
    (A : ConductorWallArea G hw) (ho : IsOpen G) (hb : Bornology.IsBounded G) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      {f : E n → F}, ContDiff ℝ 1 f → ∀ {p : ℝ}, 2 ≤ p →
      (∫ x, ‖f x‖^p ∂(A.measure : Measure (E n)))^(1/p) ≤
        C*(∫ x in G, ‖f x‖^p+‖fderiv ℝ f x‖^p)^(1/p) := by
  obtain ⟨K,hK,htrace⟩ := A.first_order_trace ho hb
  let C := (1+K)*Real.exp 1
  have hC : 0 < C := mul_pos (by linarith) (Real.exp_pos _)
  refine ⟨C,hC,?_⟩
  intro F _ _ f hf p hp
  have h1 : 1 < p := by linarith
  have h0 := zero_lt_one.trans h1
  let u (x : E n) := ‖f x‖^p
  let B (x : E n) := ‖f x‖^p+‖fderiv ℝ f x‖^p
  have hu : ContDiff ℝ 1 u := (contDiff_norm_rpow h1).comp hf
  have hB : Continuous B := hu.continuous.add ((hf.continuous_fderiv (by decide)).norm.rpow_const (fun _ => Or.inr h0.le))
  have hpos (x : E n) : 0 ≤ B x := add_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p)
  have hpt (x : E n) : |u x|+‖gradient u x‖ ≤ (p+1)*B x := by
    have hgrad : ‖gradient u x‖ = ‖fderiv ℝ u x‖ := by rw [←cartesian_gradient_dual,LinearIsometryEquiv.norm_map]
    have hg := norm_fderiv_norm_rpow_le (hf.differentiable (by decide)) (x := x) h1
    have hmix := mul_le_mul_of_nonneg_left (wall_mixed_power_le (norm_nonneg (f x)) (norm_nonneg (fderiv ℝ f x)) hp) h0.le
    rw [hgrad,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (f x)) p)]
    dsimp only [u,B] at *
    linarith only [hg,hmix,Real.rpow_nonneg (norm_nonneg (fderiv ℝ f x)) p]
  have hfin {v : E n → ℝ} (hv : Continuous v) : IntegrableOn v G volume :=
    (hv.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hstep : (∫ x, u x ∂(A.measure : Measure (E n))) ≤ K*((p+1)*(∫ x in G, B x)) := by
    refine (htrace hu (fun x _ => Real.rpow_nonneg (norm_nonneg _) _)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [←integral_const_mul]
    exact setIntegral_mono_on (hfin (hu.continuous.abs.add (cartesian_gradient_continuous hu).norm))
      (hfin (continuous_const.mul hB)) ho.measurableSet (fun x _ => hpt x)
  have hcoeff : K*(p+1) ≤ C^p := by
    rw [show C = (1+K)*Real.exp 1 from rfl,Real.mul_rpow (by linarith) (Real.exp_pos _).le,Real.exp_one_rpow]
    exact mul_le_mul ((le_add_of_nonneg_left zero_le_one).trans (Real.self_le_rpow_of_one_le (by linarith : 1 ≤ 1+K) h1.le))
      (Real.add_one_le_exp p) (by linarith) (Real.rpow_nonneg (by linarith) _)
  have hbulk : 0 ≤ ∫ x in G, B x := integral_nonneg hpos
  have hfull : (∫ x, u x ∂(A.measure : Measure (E n))) ≤ C^p*(∫ x in G, B x) := by
    rw [←mul_assoc] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right hcoeff hbulk)
  have hroot := Real.rpow_le_rpow (integral_nonneg (μ := (A.measure : Measure (E n))) (fun x => Real.rpow_nonneg (norm_nonneg (f x)) p))
    hfull (by positivity : 0 ≤ 1/p)
  rw [Real.mul_rpow (Real.rpow_nonneg hC.le _) hbulk,←Real.rpow_mul hC.le,
    show p*(1/p) = 1 by field_simp,Real.rpow_one] at hroot
  exact hroot

/-- Removing the normal component of a vector does not increase its norm
at a wall where the normal vector has unit length. -/
theorem wall_tangential_projection_norm {n : ℕ} {N v : E n} (hN : ‖N‖ = 1) :
    ‖v-inner ℝ N v • N‖ ≤ ‖v‖ := by
  have hs := norm_sub_sq_real v (inner ℝ N v • N)
  rw [norm_smul,real_inner_smul_right,hN,mul_one,Real.norm_eq_abs,sq_abs,real_inner_comm N v] at hs
  nlinarith only [hs,sq_nonneg (inner ℝ N v),norm_nonneg v,norm_nonneg (v-inner ℝ N v • N)]

/-- The trace estimate applies to the scalar field and its tangential
gradient with one constant for all exponents. The bulk derivative of the
Cartesian gradient is the full second spatial derivative in this estimate. -/
theorem ConductorWallArea.uniform_first_derivative_trace {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G}
    (A : ConductorWallArea G hw) (ho : IsOpen G) (hb : Bornology.IsBounded G) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E n → ℝ}, ContDiff ℝ 2 f → ∀ {p : ℝ}, 2 ≤ p →
      (∫ x, |f x|^p ∂(A.measure : Measure (E n)))^(1/p) ≤
        C*(∫ x in G, |f x|^p+‖fderiv ℝ f x‖^p)^(1/p) ∧
      (∫ x, ‖gradient f x-inner ℝ (A.normal x) (gradient f x) • A.normal x‖^p ∂(A.measure : Measure (E n)))^(1/p) ≤
        C*(∫ x in G, ‖gradient f x‖^p+‖fderiv ℝ (gradient f) x‖^p)^(1/p) := by
  obtain ⟨C,hC,htrace⟩ := A.uniform_power_trace ho hb
  refine ⟨C,hC,?_⟩
  intro f hf p hp
  have h0 : 0 ≤ p := by linarith
  refine ⟨by simpa only [Real.norm_eq_abs] using htrace (hf.of_le (by decide)) hp,?_⟩
  let F := gradient f
  let V (x : E n) := F x-inner ℝ (A.normal x) (F x) • A.normal x
  have hc := (cartesian_gradient_c1 hf).continuous
  have hv : Continuous V := hc.sub ((A.normal_continuous.inner (𝕜 := ℝ) hc).smul A.normal_continuous)
  have hle : (∫ x, ‖V x‖^p ∂(A.measure : Measure (E n))) ≤ ∫ x, ‖F x‖^p ∂(A.measure : Measure (E n)) := by
    apply integral_mono_ae (A.integrable_continuous hb (hv.norm.rpow_const (fun _ => Or.inr h0)))
      (A.integrable_continuous hb (hc.norm.rpow_const (fun _ => Or.inr h0)))
    filter_upwards [A.carried] with x hx
    apply Real.rpow_le_rpow (norm_nonneg _) _ h0
    apply wall_tangential_projection_norm
    let y : ↥(frontier G) := ⟨x,hx⟩
    exact (congrArg norm (A.normal_eq y)).trans (smooth_wall_normal_ray hw y).1
  exact (Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg (V x)) p)) hle (by positivity : 0 ≤ 1/p)).trans
    (htrace (cartesian_gradient_c1 hf) hp)

end Cowling
