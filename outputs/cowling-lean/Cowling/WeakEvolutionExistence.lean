module

public import Cowling.WeakEvolutionIntegral

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Cowling.Weak

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A coercive space-time form has a square-integrable variational trajectory for every
initial field. Its time primitive takes values in the dual of the form domain, identified
with that Hilbert space by Riesz representation. The form can vary measurably in time. -/
theorem variational_evolution_primitive (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (j : V →L[ℝ] H) (a : Lp V 2 μ →L[ℝ] Lp V 2 μ) {κ : ℝ} (hκ : 0 < κ)
    (ha : ∀ v, κ*‖v‖^2 ≤ inner ℝ (a v) v) (b : H) :
    ∃ u : Lp V 2 μ, ‖u‖ ≤ ‖b‖/Real.sqrt (2*κ) ∧
      ∀ᵐ t ∂μ, j.adjoint (j (u t)) = j.adjoint b - ∫ s in Iic t, (a u) s ∂μ := by
  let J := j.compLpL 2 μ
  let A := a.adjoint.toLinearMap.comp (timeFuture μ) + (J.adjoint.comp J).toLinearMap
  let Z := (timeSetIntegral μ univ).comp J.toLinearMap
  let c := Real.sqrt (2*κ)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc₂ : c^2 = 2*κ := Real.sq_sqrt (by positivity)
  have hA (f g : Lp V 2 μ) : inner ℝ (A f) g =
      inner ℝ (timeFuture μ f) (a g) + inner ℝ (J f) (J g) := by
    change inner ℝ (a.adjoint (timeFuture μ f) + J.adjoint (J f)) g = _
    rw [inner_add_left,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
  have htrace (f : Lp V 2 μ) : ‖(c • Z) f‖ ≤ ‖A f‖ := by
    let y := timeFuture μ f
    have he := time_endpoint_energy μ (J f)
    change 2*inner ℝ (timeFuture μ (J f)) (J f) = ‖Z f‖^2 at he
    rw [timeFuture_compLp,real_inner_comm] at he
    have hi := real_inner_le_norm (A f) y
    rw [hA,real_inner_comm (a y) y] at hi
    have hy : κ*‖y‖^2+‖Z f‖^2/2 ≤ ‖A f‖*‖y‖ := by
      change 2*inner ℝ (J f) (J y) = ‖Z f‖^2 at he
      linarith only [ha y,he,hi]
    change ‖c • Z f‖ ≤ ‖A f‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    apply (sq_le_sq₀ (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow,hc₂]
    nlinarith only [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 4*κ),sq_nonneg (‖A f‖-2*κ*‖y‖)]
  obtain ⟨L,hL,hrep⟩ := exists_test_contraction A (c • Z) htrace
  let u := c⁻¹ • L.adjoint b
  refine ⟨u,?_,?_⟩
  · change ‖c⁻¹ • L.adjoint b‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
    apply (L.adjoint.le_opNorm b).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg b)
  have htest (f : Lp V 2 μ) : inner ℝ (A f) u = inner ℝ (Z f) b := by
    change inner ℝ (A f) (c⁻¹ • L.adjoint b) = _
    rw [real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right,hrep]
    change c⁻¹ * inner ℝ (c • Z f) b = _
    rw [real_inner_smul_left,inv_mul_cancel_left₀ hc.ne']
  have hid : timePast μ (a u) + J.adjoint (J u) = J.adjoint (Lp.constL 2 μ ℝ b) := by
    apply ext_inner_right ℝ
    intro f
    rw [inner_add_left,time_past_future_pair,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left,time_constant_pair]
    have h := htest f
    rw [hA,real_inner_comm (a u) (timeFuture μ f),real_inner_comm (J u) (J f),real_inner_comm b (Z f)] at h
    exact h
  change timePast μ (a u) + (j.compLpL 2 μ).adjoint (J u) =
    (j.compLpL 2 μ).adjoint (Lp.constL 2 μ ℝ b) at hid
  simp only [time_comp_adjoint] at hid
  have heq := Lp.ext_iff.mp hid
  filter_upwards [heq,Lp.coeFn_add (timePast μ (a u)) (j.adjoint.compLpL 2 μ (J u)),
    timePast_ae μ (a u),j.adjoint.coeFn_compLpL (J u),j.coeFn_compLpL u,
    j.adjoint.coeFn_compLpL (Lp.constL 2 μ ℝ b),Lp.coeFn_const 2 μ b] with t eq h₁ h₂ h₃ h₄ h₅ h₆
  have hconst : (Lp.constL 2 μ ℝ b) t = b := h₆
  apply eq_sub_of_add_eq'
  simpa only [h₁,Pi.add_apply,h₂,h₃,J,h₄,h₅,hconst] using eq

end Cowling.Weak
