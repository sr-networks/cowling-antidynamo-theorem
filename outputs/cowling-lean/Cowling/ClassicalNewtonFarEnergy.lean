module

public import Cowling.ClassicalNewtonLowerEstimate
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- Far from a bounded source, the value and gradient kernels together
decay at least as the inverse cube of the distance to the origin. -/
theorem newton_lower_majorant_far {R : ℝ} {x y : E 5} (hy : ‖y‖ ≤ R) (hx : 2*R+2 ≤ ‖x‖) :
    newtonLowerMajorant (y-x)*(1+‖x‖)^3 ≤ 108 := by
  have ht := norm_sub_norm_le x y
  rw [norm_sub_rev x y] at ht
  have hr : 1 ≤ ‖y-x‖ := by linarith only [ht,hy,hx,norm_nonneg y]
  have h : 1+‖x‖ ≤ 3*‖y-x‖ := by linarith only [ht,hy,hx,norm_nonneg y]
  have h' := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖x‖) h 3
  let d := ‖y-x‖
  have hd : 0 < d := zero_lt_one.trans_le hr
  calc _ ≤ newtonLowerMajorant (y-x)*(3*d)^3 := mul_le_mul_of_nonneg_left h' (newton_lower_majorant_nonneg _)
       _ = 27+81/d := by change ((d^3)⁻¹+3*(d^4)⁻¹)*(3*d)^3 = _; field_simp; ring
       _ ≤ 108 := by have H := (div_le_iff₀ hd).mpr (by linarith only [show 1 ≤ d from hr] : (81:ℝ) ≤ 81*d); linarith only [H]

/-- The exterior decay of the Newton integral makes the potential and
all its first spatial derivatives square integrable on the entire lift. -/
theorem bounded_source_newton_first_order_square_integrable {G : Set (E 5)} (ho : IsOpen G) (hb : Bornology.IsBounded G)
    {w Z : E 5 → ℝ} (hw : ContDiff ℝ 1 w) (hZ : Continuous Z) (hfar : Tendsto w (vacuumInfinity (closure G)ᶜ) (𝓝 0))
    (he : ∀ q : TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤, (∫ y, w y*laplacian q y) = ∫ y in G, Z y*q y) :
    Integrable (fun x => newtonFirstOrderSize w x^2) := by
  obtain ⟨R,hR,hr⟩ := hb.exists_pos_norm_le
  let L := 6/(15*volume.real (ball (0:E 5) 1))
  let S := newtonFirstOrderSize w
  have hS := newton_first_order_size_continuous hw
  have hs (x : E 5) : 0 ≤ S x := add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hL : 0 ≤ L := div_nonneg (by norm_num) newton_shell_mass_pos.le
  have hI : IntegrableOn (fun y => |Z y|) G := (hZ.abs.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  let D (x : E 5) := (1+‖x‖)^3
  have hD (x : E 5) : 0 < D x := by dsimp [D]; positivity
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E 5) (2*R+2)).exists_bound_of_continuousOn
    (hS.mul ((continuous_const.add continuous_norm).pow 3)).continuousOn
  let C := max |B| (L*((∫ y in G, |Z y|)*108))
  have H (x : E 5) : S x*D x ≤ C := by
    by_cases hx : ‖x‖ ≤ 2*R+2
    · exact ((le_abs_self _).trans (hB x (mem_closedBall_zero_iff.mpr hx))).trans ((le_abs_self B).trans (le_max_left ..))
    · refine (mul_le_mul_of_nonneg_right (newton_first_order_majorized ho hb hw hZ hfar he x) (hD x).le).trans ?_
      change (L*(∫ y in G, |Z y| * newtonLowerMajorant (y-x)))*D x ≤ C
      rw [mul_assoc,←integral_mul_const]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hL) (le_max_right |B| (L*((∫ y in G, |Z y|)*108)))
      rw [←integral_mul_const]
      apply integral_mono_of_nonneg (ae_of_all _ (fun y => mul_nonneg (mul_nonneg (abs_nonneg _) (newton_lower_majorant_nonneg _)) (hD x).le)) (hI.mul_const 108)
      apply ae_restrict_of_forall_mem ho.measurableSet
      intro y hy
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (newton_lower_majorant_far (hr y hy) (le_of_not_ge hx)) (abs_nonneg (Z y))
  have hI' := integrable_one_add_norm (μ := (volume : Measure (E 5))) (by norm_num : (Module.finrank ℝ (E 5):ℝ) < 6)
  refine (hI'.const_mul (C^2)).mono' (hS.pow 2).measurable.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := (le_div_iff₀ (hD x)).mpr (H x)
  have d := pow_le_pow_left₀ (hs x) h 2
  change S x^2 ≤ C^2*(1+‖x‖)^(-(6:ℝ))
  rw [Real.rpow_neg (by positivity),show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [div_pow] at d
  change S x^2 ≤ C^2/((1+‖x‖)^3)^2 at d
  rw [←pow_mul,show 3*2 = 6 from rfl,div_eq_mul_inv] at d
  exact d

end Cowling
