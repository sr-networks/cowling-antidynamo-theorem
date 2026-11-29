module

public import Cowling.ClassicalHessianEnergy

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling

/-- Expanding smooth cutoffs are eventually one on a neighbourhood of
each point. Their values, first derivatives and all mixed derivatives
of order two have one common bound at every scale. -/
theorem hessian_exhaustion_cutoffs (n : ℕ) :
    ∃ (χ : ℕ → E n → ℝ) (C : ℝ), 1 ≤ C ∧
      (∀ m, ContDiff ℝ 2 (χ m) ∧ HasCompactSupport (χ m) ∧ ∀ x, CoordinateC2BoundAt (χ m) x C) ∧
      ∀ x, ∀ᶠ m in atTop, χ m =ᶠ[𝓝 x] fun _ => 1 := by
  let β : ContDiffBump (0:E n) := ⟨1,2,by norm_num,by norm_num⟩
  have hβ : ContDiff ℝ 2 β := β.contDiff
  obtain ⟨C,hC,hh⟩ := compact_coordinate_jet_bound β.hasCompactSupport hβ
  have H (x : E n) : CoordinateC2BoundAt (β : E n → ℝ) x C := by
    by_cases hx : x ∈ tsupport (β : E n → ℝ)
    · exact hh x hx
    · have hz : CoordinateC2BoundAt (fun _ : E n => (0:ℝ)) x C := by
        have e (i : Fin n) : spatialPartial i (fun _ : E n => (0:ℝ)) = fun _ => 0 := by funext z; simp [spatialPartial]
        simp only [CoordinateC2BoundAt,e,abs_zero]
        exact ⟨zero_le_one.trans hC,fun _ => zero_le_one.trans hC,fun _ _ => zero_le_one.trans hC⟩
      exact hz.congr_near (notMem_tsupport_iff_eventuallyEq.mp hx)
  let a (m : ℕ) := ((m:ℝ)+1)⁻¹
  have ha (m : ℕ) : 0 < a m := by dsimp [a]; positivity
  have hsmall (m : ℕ) : a m ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) m])
  let r (m : ℕ) (x : E n) := a m • x
  have hr (m : ℕ) : ContDiff ℝ 2 (r m) := contDiff_id.const_smul (a m)
  have hD (m : ℕ) : fderiv ℝ (r m) = fun _ => a m • ContinuousLinearMap.id ℝ (E n) := by
    funext x; exact ((hasFDerivAt_id x (𝕜 := ℝ)).const_smul (a m)).fderiv
  let χ (m : ℕ) := (β : E n → ℝ) ∘ r m
  refine ⟨χ,C,hC,fun m => ⟨hβ.comp (hr m),β.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (a m) (ha m).ne'),fun x => ?_⟩,?_⟩
  · have h₁ (i : Fin n) : spatialPartial i (χ m) x = a m*spatialPartial i β (r m x) := by
      unfold spatialPartial χ
      rw [fderiv_comp _ (hβ.differentiable (by decide) _) ((hr m).differentiable (by decide) _),hD]
      simp only [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
    have h₂ (i j : Fin n) : spatialPartial i (spatialPartial j (χ m)) x = (a m)^2*spatialPartial i (spatialPartial j β) (r m x) := by
      rw [cartesian_mixed_partial (hβ.comp (hr m)),cartesian_mixed_partial hβ,cartesian_hessian_comp hβ (hr m),hD,fderiv_const_apply]
      simp only [zero_apply,map_zero,zero_add,smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
      ring
    refine ⟨(H _).1,fun i => ?_,fun i j => ?_⟩
    · rw [h₁,abs_mul,abs_of_pos (ha m)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hsmall m)).trans ((H _).2.1 i)
    · rw [h₂,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by simpa using pow_le_pow_left₀ (ha m).le (hsmall m) 2)).trans ((H _).2.2 i j)
  · intro x
    obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with m hm
    have hh : x ∈ ball (0:E n) ((m:ℝ)+1) := mem_ball_zero_iff.mpr (by linarith only [hN,show (N:ℝ) ≤ m by exact_mod_cast hm])
    filter_upwards [isOpen_ball.mem_nhds hh] with y hy
    apply β.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (ha m).le]
    change ((m:ℝ)+1)⁻¹*‖y‖ ≤ 1
    rw [←div_eq_inv_mul]
    exact (div_le_one (by positivity)).mpr (mem_ball_zero_iff.mp hy).le

end Cowling
