module

public import Cowling.ClassicalNewtonKernel
public import Cowling.ClassicalCoefficientBounds
public import Cowling.ClassicalNewtonSource

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical
namespace Cowling
open Weak

/-- The unnormalized five-dimensional Newton kernel uses the sign
convention in which its Laplacian is a positive point mass. -/
def newtonRawKernel (x : E 5) : ℝ := -(‖x‖^3)⁻¹

/-- A scaled regularization agrees exactly with the Newton kernel
outside its core. -/
def newtonRegularization (c : E 5) (ε : ℝ) (y : E 5) :=
  (ε^3)⁻¹*newtonRadialProfile (‖ε⁻¹ • (y-c)‖^2)

theorem newton_regularization_smooth (c : E 5) (ε : ℝ) : ContDiff ℝ ∞ (newtonRegularization c ε) :=
  contDiff_const.mul (newton_profile_smooth.comp (((contDiff_id.sub contDiff_const).const_smul ε⁻¹).norm_sq ℝ))

theorem newton_regularization_value (c y : E 5) {ε : ℝ} (hε : 0 < ε) :
    newtonRegularization c ε y = Real.smoothTransition (4*‖ε⁻¹ • (y-c)‖^2-1)*newtonRawKernel (y-c) := by
  rw [newtonRegularization,newtonRadialProfile,show (-3/2:ℝ) = -((3:ℕ):ℝ)/2 by norm_num,
    newton_rpow_squared _ (norm_nonneg _)]
  have he : (‖ε⁻¹ • (y-c)‖^3)⁻¹ = ε^3*(‖y-c‖^3)⁻¹ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),mul_pow,mul_inv_rev,inv_pow,inv_inv,mul_comm]
  rw [he,newtonRawKernel]
  generalize Real.smoothTransition _ = A
  calc _ = ((ε^3)⁻¹*ε^3)*(A * -(‖y-c‖^3)⁻¹) := by ring
       _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hε.ne'),one_mul]

theorem newton_regularization_bound (c y : E 5) {ε : ℝ} (hε : 0 < ε) :
    |newtonRegularization c ε y| ≤ (‖y-c‖^3)⁻¹ := by
  rw [newton_regularization_value c y hε,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _),
    newtonRawKernel,abs_neg,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))]
  exact mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)

theorem newton_regularization_outside (c y : E 5) {ε : ℝ} (hε : 0 < ε) (hr : ε ≤ ‖y-c‖) :
    newtonRegularization c ε y = newtonRawKernel (y-c) := by
  have h : 1 ≤ ‖ε⁻¹ • (y-c)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),←div_eq_inv_mul]
    exact (one_le_div hε).mpr hr
  rw [newton_regularization_value c y hε,Real.smoothTransition.one_of_one_le (by nlinarith only [sq_nonneg (‖ε⁻¹ • (y-c)‖-1),h]),one_mul]

/-- Translation and dilation multiply the Cartesian Laplacian by the
square of the dilation factor. -/
theorem cartesian_laplacian_dilation {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) (c x : E n) :
    laplacian (fun y => f (s • (y-c))) x = s^2*laplacian f (s • (x-c)) := by
  let r (y : E n) := s • (y-c)
  have hr : ContDiff ℝ 2 r := (contDiff_id.sub contDiff_const).const_smul s
  have hD : fderiv ℝ r = fun _ => s • ContinuousLinearMap.id ℝ (E n) := by
    funext z
    exact (((hasFDerivAt_id z (𝕜 := ℝ)).sub_const c).const_smul s).fderiv
  have hh (i : Fin n) : spatialPartial i (spatialPartial i (f ∘ r)) x = s^2*spatialPartial i (spatialPartial i f) (r x) := by
    rw [cartesian_mixed_partial (hf.comp hr),cartesian_mixed_partial hf,cartesian_hessian_comp hf hr,hD,fderiv_const_apply]
    simp only [zero_apply,map_zero,zero_add,smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
    ring
  change (∑ i, spatialPartial i (spatialPartial i (f ∘ r)) x) = _
  simp only [hh,Finset.mul_sum,laplacian,r]

theorem newton_regularization_laplacian (c y : E 5) {ε : ℝ} (hε : 0 < ε) :
    laplacian (newtonRegularization c ε) y = (ε^5)⁻¹*newtonShellProfile ‖ε⁻¹ • (y-c)‖ := by
  let F (x : E 5) := newtonRadialProfile (‖x‖^2)
  have hF : ContDiff ℝ 2 F := (newton_profile_smooth.of_le (by simp)).comp (contDiff_id.norm_sq ℝ)
  have hr : ContDiff ℝ 2 (fun x : E 5 => ε⁻¹ • (x-c)) := (contDiff_id.sub contDiff_const).const_smul ε⁻¹
  change laplacian (fun x => (ε^3)⁻¹*F (ε⁻¹ • (x-c))) y = _
  rw [cartesian_laplacian_const_mul (f := fun x => F (ε⁻¹ • (x-c))) (hF.comp hr).contDiffAt,cartesian_laplacian_dilation hF,
    show laplacian F (ε⁻¹ • (y-c)) = _ from newton_core_laplacian _]
  field_simp [hε.ne']

/-- Subtracting the two smooth regularizations gives a compact test
because the two kernels agree beyond the larger radius. -/
theorem newton_difference_compact (c : E 5) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasCompactSupport (fun y => newtonRegularization c a y-newtonRegularization c b y) := by
  apply (isCompact_closedBall c (max a b)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have h : max a b < ‖x-c‖ := lt_of_not_ge (show ¬ ‖x-c‖ ≤ max a b from hn)
  exact hx (by change newtonRegularization c a x-newtonRegularization c b x = 0
               rw [newton_regularization_outside c x ha ((le_max_left ..).trans h.le),
    newton_regularization_outside c x hb ((le_max_right ..).trans h.le),sub_self])

/-- The two-scale test is a smooth compactly supported test on the whole lift. -/
def newtonDifferenceTest (c : E 5) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    TestFunction (⊤ : TopologicalSpace.Opens (E 5)) ℝ ⊤ :=
  ⟨fun y => newtonRegularization c a y-newtonRegularization c b y,
    (newton_regularization_smooth c a).sub (newton_regularization_smooth c b),newton_difference_compact c ha hb,subset_univ _⟩

end Cowling
