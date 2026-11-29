module

public import Cowling.ClassicalNewtonDerivative

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

theorem newton_smooth_laplacian {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (laplacian f) := by
  have h {g : E n → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin n) : ContDiff ℝ ∞ (spatialPartial i g) :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ContDiff.sum (fun i _ => h (h hf i) i)

def newtonUnitShellTest : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤ := by
  let f (y : E 5) := newtonRadialProfile (‖y‖^2)
  have h : ContDiff ℝ ∞ f := newton_profile_smooth.comp (contDiff_id.norm_sq ℝ)
  have he : laplacian f = fun y => newtonShellProfile ‖y‖ := funext newton_core_laplacian
  refine ⟨fun y => newtonShellProfile ‖y‖,he ▸ newton_smooth_laplacian h,?_,subset_univ _⟩
  simpa only [inv_one,sub_zero,one_smul] using newton_shell_compact (0:E 5) zero_lt_one

theorem newton_test_partial_coe {n : ℕ} (p : TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤) (i : Fin n) :
    (TestFunction.lineDerivCLM (k := ⊤) ℝ (EuclideanSpace.single i 1) p : E n → ℝ) = spatialPartial i p := by
  funext x
  change ((TestFunction.fderivCLM ℝ ⊤ ⊤ p) x) _ = _
  simp [TestFunction.fderivCLM_apply,spatialPartial]

/-- The derivative of the distributional source identity uses the
derivative of the smooth test against the current. The current itself
can jump at each interface. -/
theorem newton_source_partial_pair {G : Set (E 5)} {w z : E 5 → ℝ} (hw : ContDiff ℝ 1 w)
    (he : ∀ p : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤,
      (∫ y, w y*laplacian p y) = ∫ y in G, z y*p y) (i : Fin 5) (p : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤) :
    (∫ y, spatialPartial i w y*laplacian p y) = -(∫ y in G, z y*spatialPartial i p y) := by
  let dp := TestFunction.lineDerivCLM (k := ⊤) ℝ (EuclideanSpace.single i 1) p
  have hL : HasCompactSupport (laplacian p) := p.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => by_contra fun hn => hx (cartesian_laplacian_zero_off hn)) (isClosed_tsupport _))
  let L : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤ :=
    ⟨laplacian p,newton_smooth_laplacian p.contDiff,hL,subset_univ _⟩
  have hp := (locally_lipschitz_partial_pair hw.locallyLipschitz i L).2
  change (∫ x, w x*spatialPartial i (laplacian p) x) = -(∫ x, spatialPartial i w x*laplacian p x) at hp
  have hdp : laplacian dp = spatialPartial i (laplacian p) := by
    rw [show (dp : E 5 → ℝ) = _ from newton_test_partial_coe p i]
    exact funext (fun x => cartesian_laplacian_partial (p.contDiff.contDiffAt.of_le (by simp)) i)
  have h := he dp
  rw [hdp,show (dp : E 5 → ℝ) = _ from newton_test_partial_coe p i,hp] at h
  linarith only [h]

/-- A contracting shell recovers the value of any continuous field.
Only its values on a compact neighborhood of the center enter the limit. -/
theorem newton_contracting_shell {g : E 5 → ℝ} (hg : Continuous g) (c : E 5) :
    let a (j : ℕ) := 1/((j:ℝ)+1)
    Tendsto (fun j => ∫ v, g (c+a j • v)*newtonShellProfile ‖v‖) atTop (𝓝 (g c*(15*volume.real (ball (0:E 5) 1)))) := by
  intro a
  obtain ⟨M,hM⟩ := (isCompact_closedBall c 1).exists_bound_of_continuousOn hg.continuousOn
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := newtonUnitShellTest.continuous
  have h := tendsto_integral_of_dominated_convergence (μ := volume) (f := fun v => g c*newtonShellProfile ‖v‖)
    (F := fun j v => g (c+a j • v)*newtonShellProfile ‖v‖) (fun v => |M| * |newtonShellProfile ‖v‖|)
    (fun j => ((hg.comp (continuous_const.add (continuous_id.const_smul (a j)))).mul hs).aestronglyMeasurable)
    (newton_unit_shell_integrable.abs.const_mul |M|) (fun j => ae_of_all _ (fun v => by
      rw [Real.norm_eq_abs,abs_mul]
      by_cases hv : 1 ≤ ‖v‖
      · simp [newton_shell_outside hv]
      have hpa : 0 ≤ a j := by dsimp [a]; positivity
      have hap : a j ≤ 1 := (div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j))
      have hc : c+a j • v ∈ closedBall c 1 := by
        rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hpa]
        exact (mul_le_mul hap (le_of_not_ge hv) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact mul_le_mul_of_nonneg_right ((hM _ hc).trans (le_abs_self M)) (abs_nonneg _)))
    (ae_of_all _ (fun v => by
      have h₁ : Tendsto (fun j => c+a j • v) atTop (𝓝 (c+(0:ℝ) • v)) := tendsto_const_nhds.add (ha.smul tendsto_const_nhds)
      simpa only [zero_smul,add_zero,Function.comp_def] using (hg.continuousAt.tendsto.comp h₁).mul_const (newtonShellProfile ‖v‖)))
  rwa [integral_const_mul,newton_shell_mass] at h

/-- For a bounded potential the integral of its derivative against an
expanding shell tends to zero. Integration by parts requires no decay
assumption on the gradient. -/
theorem newton_expanding_gradient_shell {w : E 5 → ℝ} (hw : ContDiff ℝ 1 w) {M : ℝ} (hm : ∀ y, |w y| ≤ M)
    (c : E 5) (i : Fin 5) :
    let b (j : ℕ) := (j:ℝ)+1
    Tendsto (fun j => ∫ v, spatialPartial i w (c+b j • v)*newtonShellProfile ‖v‖) atTop (𝓝 0) := by
  intro b
  let S := newtonUnitShellTest
  let P := spatialPartial i S
  let C := M*∫ v, |P v|
  have hP : Integrable P := by
    rw [show P = _ from (newton_test_partial_coe S i).symm]
    exact (TestFunction.lineDerivCLM (k := ⊤) ℝ (EuclideanSpace.single i 1) S).continuous.integrable_of_hasCompactSupport
      (TestFunction.lineDerivCLM (k := ⊤) ℝ (EuclideanSpace.single i 1) S).hasCompactSupport
  have hb (j : ℕ) : 0 < b j := by dsimp [b]; positivity
  have bound (j : ℕ) : ‖∫ v, spatialPartial i w (c+b j • v)*newtonShellProfile ‖v‖‖ ≤ (1/b j)*C := by
    let r (v : E 5) := c+b j • v
    have hr : ContDiff ℝ 1 r := contDiff_const.add (contDiff_id.const_smul (b j))
    have hD (v : E 5) : HasFDerivAt r (b j • ContinuousLinearMap.id ℝ (E 5)) v :=
      ((hasFDerivAt_id v (𝕜 := ℝ)).const_smul (b j)).const_add c
    have hpartial (v : E 5) : spatialPartial i (w ∘ r) v = b j*spatialPartial i w (r v) := by
      unfold spatialPartial
      rw [(((hw.differentiable (by decide) (r v)).hasFDerivAt).comp v (hD v)).fderiv]
      simp only [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
    have h := (locally_lipschitz_partial_pair (hw.comp hr).locallyLipschitz i S).2
    simp_rw [hpartial,mul_assoc] at h
    rw [integral_const_mul] at h
    change (∫ v, w (r v)*P v) = -(b j*(∫ v, spatialPartial i w (r v)*newtonShellProfile ‖v‖)) at h
    have hi : ‖∫ v, w (r v)*P v‖ ≤ C := by
      change _ ≤ M*∫ v, |P v|
      rw [←integral_const_mul]
      apply norm_integral_le_of_norm_le (hP.abs.const_mul M) (ae_of_all _ (fun v => ?_))
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hm _) (abs_nonneg _)
    rw [h,norm_neg,norm_mul,Real.norm_of_nonneg (hb j).le] at hi
    change ‖∫ v, spatialPartial i w (r v)*newtonShellProfile ‖v‖‖ ≤ _
    rw [one_div,←div_eq_inv_mul]
    apply (le_div_iff₀ (hb j)).2
    rwa [mul_comm]
  have he : Tendsto (fun j => 1/b j) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact squeeze_zero_norm bound (by simpa only [zero_mul] using he.mul_const C)

end Cowling
