module

public import Cowling.ClassicalNewtonRepresentation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- This is the derivative of the raw kernel in its integration
variable. Reversing the variable contributes the sign in the
potential gradient formula. -/
def newtonRawDerivative (i : Fin 5) (v : E 5) : ℝ := 3*v i*(‖v‖^5)⁻¹

theorem newton_raw_derivative_bound (i : Fin 5) (v : E 5) :
    |newtonRawDerivative i v| ≤ 3*(‖v‖^4)⁻¹ := by
  by_cases hv : v = 0
  · simp [newtonRawDerivative,hv]
  have hn := (norm_pos_iff.mpr hv).ne'
  have he : ‖v‖*(‖v‖^5)⁻¹ = (‖v‖^4)⁻¹ := by field_simp
  simp only [newtonRawDerivative,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 5))]
  calc _ ≤ (3*‖v‖)*(‖v‖^5)⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (by norm_num)) (by positivity)
       _ = _ := by rw [mul_assoc,he]

theorem newton_core_partial (i : Fin 5) (v : E 5) :
    spatialPartial i (fun y : E 5 => newtonRadialProfile (‖y‖^2)) v = deriv newtonRadialProfile (‖v‖^2)*(2*v i) := by
  have d := (newton_profile_smooth.differentiable (by simp) (‖v‖^2)).hasDerivAt.comp_hasFDerivAt v ((hasFDerivAt_id v (𝕜 := ℝ)).norm_sq)
  change fderiv ℝ (newtonRadialProfile ∘ fun y : E 5 => ‖id y‖^2) v _ = _
  rw [d.fderiv]
  simp [innerSL_apply_apply,EuclideanSpace.inner_single_right]

theorem newton_core_partial_at_zero (i : Fin 5) :
    spatialPartial i (fun y : E 5 => newtonRadialProfile (‖y‖^2)) 0 = 0 := by
  rw [newton_core_partial]
  simp

theorem newton_core_partial_outside (i : Fin 5) {v : E 5} (hv : 1 ≤ ‖v‖) :
    spatialPartial i (fun y : E 5 => newtonRadialProfile (‖y‖^2)) v = newtonRawDerivative i v := by
  rw [newton_core_partial,newton_profile_deriv_outside (by nlinarith only [sq_nonneg (‖v‖-1),hv]),
    show (-5/2:ℝ) = -((5:ℕ):ℝ)/2 by norm_num,newton_rpow_squared _ (norm_nonneg _),newtonRawDerivative]
  ring

/-- A single integrable inverse fourth power majorizes all regularized
first derivatives, including inside their shrinking cores. -/
theorem newton_core_partial_bound (i : Fin 5) :
    ∃ A : ℝ, 3 ≤ A ∧ ∀ v : E 5, |spatialPartial i (fun y : E 5 => newtonRadialProfile (‖y‖^2)) v| ≤ A*(‖v‖^4)⁻¹ := by
  let f (v : E 5) := newtonRadialProfile (‖v‖^2)
  have hf : ContDiff ℝ 2 f := (newton_profile_smooth.of_le (by simp)).comp (contDiff_id.norm_sq ℝ)
  have hd : Continuous (spatialPartial i f) := (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E 5) 1).exists_bound_of_continuousOn hd.continuousOn
  let A := max 3 B
  have hA : 3 ≤ A := le_max_left ..
  refine ⟨A,hA,?_⟩
  intro v
  by_cases hv : 1 ≤ ‖v‖
  · rw [newton_core_partial_outside i hv]
    exact (newton_raw_derivative_bound i v).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  by_cases hz : v = 0
  · simp [hz,newton_core_partial_at_zero]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hz
  have h₄ : ‖v‖^4 ≤ 1 := pow_le_one₀ hn.le (le_of_not_ge hv)
  have hin : 1 ≤ (‖v‖^4)⁻¹ := (one_le_inv₀ (pow_pos hn 4)).2 h₄
  have hl : |spatialPartial i f v| ≤ A := (hB v (mem_closedBall_zero_iff.mpr (le_of_not_ge hv))).trans (le_max_right ..)
  exact hl.trans (le_mul_of_one_le_right (by linarith only [hA]) hin)

theorem newton_regularization_partial (i : Fin 5) (c y : E 5) {a : ℝ} (ha : 0 < a) :
    spatialPartial i (newtonRegularization c a) y = (a^4)⁻¹*spatialPartial i (fun v : E 5 => newtonRadialProfile (‖v‖^2)) (a⁻¹ • (y-c)) := by
  let f (v : E 5) := newtonRadialProfile (‖v‖^2)
  let r (v : E 5) := a⁻¹ • (v-c)
  have hf : ContDiff ℝ 2 f := (newton_profile_smooth.of_le (by simp)).comp (contDiff_id.norm_sq ℝ)
  have hr : HasFDerivAt r (a⁻¹ • ContinuousLinearMap.id ℝ (E 5)) y := ((hasFDerivAt_id y (𝕜 := ℝ)).sub_const c).const_smul a⁻¹
  have h := (((hf.differentiable (by decide) (r y)).hasFDerivAt.comp y hr).const_smul ((a^3)⁻¹))
  have h' : HasFDerivAt (newtonRegularization c a) _ y := h
  unfold spatialPartial
  rw [h'.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,f,r]
  field_simp [ha.ne']

theorem newton_regularization_partial_outside (i : Fin 5) (c y : E 5) {a : ℝ} (ha : 0 < a) (hr : a ≤ ‖y-c‖) :
    spatialPartial i (newtonRegularization c a) y = newtonRawDerivative i (y-c) := by
  have h : 1 ≤ ‖a⁻¹ • (y-c)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),←div_eq_inv_mul]
    exact (one_le_div ha).mpr hr
  rw [newton_regularization_partial i c y ha,newton_core_partial_outside i h,newtonRawDerivative,newtonRawDerivative,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),mul_pow,mul_inv_rev,inv_pow,inv_inv]
  change (a^4)⁻¹*(3*(a⁻¹*(y-c) i)*((‖y-c‖^5)⁻¹*a^5)) = _
  field_simp [ha.ne']

theorem newton_regularization_partial_bound (i : Fin 5) :
    ∃ A : ℝ, 3 ≤ A ∧ ∀ (c y : E 5) {a : ℝ}, 0 < a → |spatialPartial i (newtonRegularization c a) y| ≤ A*(‖y-c‖^4)⁻¹ := by
  obtain ⟨A,hA,h⟩ := newton_core_partial_bound i
  refine ⟨A,hA,?_⟩
  intro c y a ha
  rw [newton_regularization_partial i c y ha,abs_mul,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le 4))]
  refine (mul_le_mul_of_nonneg_left (h _) (by positivity : 0 ≤ (a^4)⁻¹)).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),mul_pow,mul_inv_rev,inv_pow,inv_inv]
  field_simp [ha.ne']

/-- The derivative of the two-scale compact test converges pointwise
to the derivative kernel with the integrable bound proved above. -/
theorem newton_difference_partial_converges (i : Fin 5) (c y : E 5) :
    let a (j : ℕ) := 1/((j:ℝ)+1)
    let b (j : ℕ) := (j:ℝ)+1
    Tendsto (fun j => spatialPartial i (newtonRegularization c (a j)) y-spatialPartial i (newtonRegularization c (b j)) y)
      atTop (𝓝 (newtonRawDerivative i (y-c))) := by
  intro a b
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpa (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hpb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have h₁ : Tendsto (fun j => spatialPartial i (newtonRegularization c (a j)) y) atTop (𝓝 (newtonRawDerivative i (y-c))) := by
    by_cases hy : y = c
    · subst y
      apply tendsto_const_nhds.congr
      intro j
      simp [newton_regularization_partial i _ _ (hpa j),newtonRawDerivative,newton_core_partial_at_zero]
    · have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
      exact tendsto_const_nhds.congr' ((ha.eventually_le_const hp).mono (fun n hn => (newton_regularization_partial_outside i c y (hpa n) hn).symm))
  let f (v : E 5) := newtonRadialProfile (‖v‖^2)
  have hf : ContDiff ℝ 2 f := (newton_profile_smooth.of_le (by simp)).comp (contDiff_id.norm_sq ℝ)
  have hd : Continuous (spatialPartial i f) := (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  have hs : Tendsto (fun j => a j • (y-c)) atTop (𝓝 (0:E 5)) := by simpa only [zero_smul] using ha.smul (tendsto_const_nhds (x := y-c))
  have h₂ : Tendsto (fun j => spatialPartial i (newtonRegularization c (b j)) y) atTop (𝓝 0) := by
    have he (n : ℕ) : (b n)⁻¹ = a n := (one_div _).symm
    have ht := (ha.pow 4).mul (hd.continuousAt.tendsto.comp hs)
    simp only [zero_pow (by decide : 4 ≠ 0),zero_mul,Function.comp_def] at ht
    exact ht.congr (fun n => by rw [newton_regularization_partial i c y (hpb n),←inv_pow,he])
  simpa only [sub_zero] using h₁.sub h₂

end Cowling
