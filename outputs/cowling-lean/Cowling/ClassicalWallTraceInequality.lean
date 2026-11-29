module

public import Cowling.ClassicalVacuumWallEnergy

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Classical
namespace Cowling

open Weak

/-- Every smooth bounded wall admits a continuously differentiable vector
field whose outward normal component is at least one everywhere on it. -/
theorem ConductorWallArea.transverse_field {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G}
    (A : ConductorWallArea G hw) (ho : IsOpen G) (hb : Bornology.IsBounded G) :
    ∃ V : E n → E n, ContDiff ℝ 1 V ∧ ∀ x ∈ frontier G, 1 ≤ inner ℝ (A.normal x) (V x) := by
  obtain ⟨ρ⟩ := smooth_wall_global_defining_function ho hw hb
  obtain ⟨m,hm,hcol⟩ := ρ.gradient_collar hb
  refine ⟨fun x => m⁻¹ • gradient ρ.value x,((cartesian_gradient_smooth ρ.smooth).of_le (by simp)).const_smul _,?_⟩
  intro x hx
  let y : ↥(frontier G) := ⟨x,hx⟩
  have hnorm := hcol x (frontier_subset_closure hx) (by rw [(ρ.wall x).mp hx,abs_zero]; exact hm.le)
  have hdot : inner ℝ (A.normal x) (gradient ρ.value x) = ‖gradient ρ.value x‖ := by
    change inner ℝ (A.normal y) (gradient ρ.value y) = _
    rw [A.normal_eq y,←ρ.normal_eq hw y,real_inner_comm,←InnerProductSpace.toDual_apply_apply,cartesian_gradient_dual,wall_defining_normal_derivative]
  change 1 ≤ inner ℝ (A.normal x) (m⁻¹ • gradient ρ.value x)
  rw [real_inner_smul_right,hdot,←div_eq_inv_mul]
  exact (one_le_div hm).mpr hnorm

/-- The boundary integral of any scalar nonnegative on the wall is
controlled by its bulk integral and the bulk integral of its gradient. -/
theorem ConductorWallArea.first_order_trace {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G}
    (A : ConductorWallArea G hw) (ho : IsOpen G) (hb : Bornology.IsBounded G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E n → ℝ}, ContDiff ℝ 1 f → (∀ x ∈ frontier G, 0 ≤ f x) →
      (∫ x, f x ∂(A.measure : Measure (E n))) ≤ C*(∫ x in G, |f x|+‖gradient f x‖) := by
  obtain ⟨V,hV,hface⟩ := A.transverse_field ho hb
  obtain ⟨a,ha⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hV.continuous.continuousOn
  obtain ⟨b,hb'⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (cartesian_divergence_continuous hV).continuousOn
  let C := max 0 (max a b)
  have hC : 0 ≤ C := le_max_left ..
  refine ⟨C,hC,?_⟩
  intro f hf hpos
  let F (x : E n) := f x • V x
  have hF : ContDiff ℝ 1 F := hf.smul hV
  have hscalar : Continuous (fun x => |f x|+‖gradient f x‖) := hf.continuous.abs.add (cartesian_gradient_continuous hf).norm
  calc
    _ ≤ ∫ x, inner ℝ (A.normal x) (F x) ∂(A.measure : Measure (E n)) := by
      apply integral_mono_ae (A.integrable_continuous hb hf.continuous) (A.integrable_continuous hb (A.normal_continuous.inner hF.continuous))
      filter_upwards [A.carried] with x hx
      change f x ≤ inner ℝ (A.normal x) (f x • V x)
      rw [real_inner_smul_right]
      exact le_mul_of_one_le_right (hpos x hx) (hface x hx)
    _ = ∫ x in G, divergence F x := (A.gauss F hF).symm
    _ ≤ ∫ x in G, C*(|f x|+‖gradient f x‖) := by
      apply setIntegral_mono_on ((cartesian_divergence_continuous hF).continuousOn.integrableOn_compact hb.isCompact_closure |>.mono_set subset_closure)
        ((continuous_const.mul hscalar).continuousOn.integrableOn_compact hb.isCompact_closure |>.mono_set subset_closure) ho.measurableSet
      intro x hx
      change divergence F x ≤ C*(|f x|+‖gradient f x‖)
      rw [cartesian_divergence_smul (hf.differentiable (by decide) _) (hV.differentiable (by decide) _),mul_add]
      have haC : ‖V x‖ ≤ C := (ha x (subset_closure hx)).trans ((le_max_left a b).trans (le_max_right ..))
      have hbC : |divergence V x| ≤ C := (hb' x (subset_closure hx)).trans ((le_max_right a b).trans (le_max_right ..))
      apply add_le_add
      · calc
          _ ≤ |f x*divergence V x| := le_abs_self _
          _ ≤ C*|f x| := by rw [abs_mul,mul_comm C]; exact mul_le_mul_of_nonneg_left hbC (abs_nonneg _)
      · exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right haC (norm_nonneg _))
    _ = _ := integral_const_mul ..

/-- The trace of a square admits an arbitrarily small multiple of bulk
gradient energy. The other constant depends only on the fixed geometry. -/
theorem ConductorWallArea.quadratic_trace {n : ℕ} {G : Set (E n)} {hw : SmoothBoundary G}
    (A : ConductorWallArea G hw) (ho : IsOpen G) (hb : Bornology.IsBounded G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E n → ℝ}, ContDiff ℝ 1 f → ∀ {σ : ℝ}, 0 < σ →
      (∫ x, (f x)^2 ∂(A.measure : Measure (E n))) ≤
        σ*(∫ x in G, ‖gradient f x‖^2)+C*(1+σ⁻¹)*(∫ x in G, (f x)^2) := by
  obtain ⟨K,hK,htrace⟩ := A.first_order_trace ho hb
  let C := K+K^2
  have hC : 0 ≤ C := add_nonneg hK (sq_nonneg _)
  refine ⟨C,hC,?_⟩
  intro f hf σ hσ
  let f₂ (x : E n) := (f x)^2
  have h₂ : ContDiff ℝ 1 f₂ := hf.pow 2
  have hg (x : E n) : gradient f₂ x = (2*f x) • gradient f x := by
    apply (InnerProductSpace.toDual ℝ (E n)).injective
    rw [map_smul,cartesian_gradient_dual,cartesian_gradient_dual]
    have hd := (((hf.differentiable (by decide) x).hasFDerivAt).pow 2).fderiv
    simpa [f₂] using hd
  have hpoint (x : E n) : K*(|f₂ x|+‖gradient f₂ x‖) ≤ σ*‖gradient f x‖^2+C*(1+σ⁻¹)*(f x)^2 := by
    rw [hg,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_of_nonneg (sq_nonneg _)]
    change K*((f x)^2+2*|f x| * ‖gradient f x‖) ≤ _
    have hsq : 0 ≤ (σ*‖gradient f x‖-K*|f x|)^2 := sq_nonneg _
    have hy : 2*K*|f x| * ‖gradient f x‖ ≤ σ*‖gradient f x‖^2+K^2*σ⁻¹*(f x)^2 := by
      apply le_of_mul_le_mul_left (a := σ) _ hσ
      calc
        _ ≤ σ^2*‖gradient f x‖^2+K^2*(f x)^2 := by nlinarith only [hsq,sq_abs (f x),congrArg (K^2 * ·) (sq_abs (f x))]
        _ = _ := by field_simp
    have hcoef : K+K^2*σ⁻¹ ≤ C*(1+σ⁻¹) := by
      dsimp only [C]
      nlinarith only [sq_nonneg K,mul_nonneg hK (inv_nonneg.mpr hσ.le)]
    nlinarith only [hy,mul_le_mul_of_nonneg_right hcoef (sq_nonneg (f x))]
  have hfin {v : E n → ℝ} (hv : Continuous v) : IntegrableOn v G volume :=
    (hv.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  calc
    _ ≤ K*(∫ x in G, |f₂ x|+‖gradient f₂ x‖) := htrace h₂ (fun x _ => sq_nonneg (f x))
    _ = ∫ x in G, K*(|f₂ x|+‖gradient f₂ x‖) := (integral_const_mul ..).symm
    _ ≤ ∫ x in G, σ*‖gradient f x‖^2+C*(1+σ⁻¹)*(f x)^2 := by
      apply setIntegral_mono_on (hfin (continuous_const.mul (h₂.continuous.abs.add (cartesian_gradient_continuous h₂).norm)))
        (hfin ((continuous_const.mul ((cartesian_gradient_continuous hf).norm.pow 2)).add (continuous_const.mul (hf.continuous.pow 2)))) ho.measurableSet
      exact fun x _ => hpoint x
    _ = _ := by rw [integral_add (f := fun x => σ*‖gradient f x‖^2) (g := fun x => C*(1+σ⁻¹)*(f x)^2) (hfin (continuous_const.mul ((cartesian_gradient_continuous hf).norm.pow 2)))
                  (hfin (continuous_const.mul (hf.continuous.pow 2))),integral_const_mul,integral_const_mul]

end Cowling
