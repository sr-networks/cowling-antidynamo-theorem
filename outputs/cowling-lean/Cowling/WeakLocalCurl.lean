module

public import Cowling.WeakCurlSobolev
public import Cowling.WeakWeightProduct

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff
namespace Cowling.Weak

/-- The fixed cutoff is rotationally invariant and is identically one on the
chosen ball. Its gradient bound depends only on that ball. -/
theorem radial_field_cutoff (R : ℝ) (hR : 0 < R) :
    ∃ (χ : Test ℝ) (L : ℝ), 0 ≤ L ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ R → χ x = 1) ∧ (∀ θ x, χ (rotate θ x) = χ x) ∧
      ∀ x, ‖gradient χ x‖ ≤ L := by
  let g := fun x : E 3 => Real.smoothTransition (1+R^2-‖x‖^2)
  have hs : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hk : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E 3) (R+1))
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    by_contra! hh
    have h := (sq_lt_sq₀ (by linarith : 0 ≤ R+1) (norm_nonneg x)).mpr hh
    exact hx (Real.smoothTransition.zero_of_nonpos (by linarith))
  let χ : Test ℝ := ⟨g,hs,hk,subset_univ _⟩
  let j := gradTest χ
  obtain ⟨D,hD⟩ := j.hasCompactSupport.exists_bound_of_continuous j.continuous
  refine ⟨χ,max 0 D,le_max_left ..,fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_,?_,?_⟩
  · intro x hx; apply Real.smoothTransition.one_of_one_le
    linarith only [(sq_le_sq₀ (norm_nonneg x) hR.le).mpr hx]
  · intro θ x; change g (rotate θ x) = g x; simp [g,rotate_norm]
  · intro x; exact (hD x).trans (le_max_right ..)

def cutoffTest (χ : Test ℝ) {f : E 3 → E 3} (hf : ContDiff ℝ ∞ f) : Test (E 3) :=
  ⟨fun x => χ x • f x,χ.contDiff.smul hf,χ.hasCompactSupport.smul_right,subset_univ _⟩

/-- This is the physical product rule for the curl of a scalar cutoff times a field. -/
theorem cutoffTest_curl (χ : Test ℝ) {f : E 3 → E 3} (hf : ContDiff ℝ ∞ f) (x : E 3) :
    curl3 (cutoffTest χ hf) x = cross3 (gradient χ x) (f x)+χ x • curl3 f x := by
  have h (i j : Fin 3) : spatialPartial i (fun y => cutoffTest χ hf y j) x =
      χ x*spatialPartial i (fun y => f y j) x+f x j*spatialPartial i χ x :=
    partial_mul (χ.contDiff.differentiable (by simp) x)
      (((EuclideanSpace.proj j : E 3 →L[ℝ] ℝ).differentiable.comp (hf.differentiable (by simp))) x) i
  ext i; fin_cases i <;> simp [curl3,cross3,gradient,h] <;> ring

/-- Localizing a smooth solenoidal field costs only its physical field and
curl norms. This also covers fields extending through the unbounded vacuum. -/
theorem cutoffTest_energy (χ : Test ℝ) {L : ℝ} (hχ : ∀ x, |χ x| ≤ 1) (hL : ∀ x, ‖gradient χ x‖ ≤ L)
    {f : E 3 → E 3} (hf : ContDiff ℝ ∞ f) (hd : ∀ x, divergence f x = 0)
    (hf₂ : MemLp f 2 volume) (hj₂ : MemLp (curl3 f) 2 volume) :
    let X := cutoffTest χ hf
    (∫ x, ‖curl3 X x‖^2)+(∫ x, (divergence X x)^2) ≤
      3*L^2*(∫ x, ‖f x‖^2)+2*(∫ x, ‖curl3 f x‖^2) := by
  let X := cutoffTest χ hf
  let d := partialTest 0 (coordTest X 0)+partialTest 1 (coordTest X 1)+partialTest 2 (coordTest X 2)
  have hd' (x) : d x = divergence X x := by
    change spatialPartial 0 (fun y => X y 0) x + spatialPartial 1 (fun y => X y 1) x +
      spatialPartial 2 (fun y => X y 2) x = ∑ i : Fin 3, spatialPartial i (fun y => X y i) x
    simp [Fin.sum_univ_three,add_assoc]
  have hi : Integrable (fun x => (divergence X x)^2) volume := by
    simpa only [pow_two,hd'] using test_product_integrable d d
  have hc : Integrable (fun x => ‖curl3 X x‖^2) volume := by
    have h := (curlTest X).continuous.memLp_of_hasCompactSupport (curlTest X).hasCompactSupport (p := 2) (μ := volume)
    simpa only [curlTest_apply] using (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hiF := (memLp_two_iff_integrable_sq_norm hf₂.aestronglyMeasurable).mp hf₂
  have hiJ := (memLp_two_iff_integrable_sq_norm hj₂.aestronglyMeasurable).mp hj₂
  change (∫ x, ‖curl3 X x‖^2)+(∫ x, (divergence X x)^2) ≤ _
  rw [←integral_add hc hi,←integral_const_mul,←integral_const_mul,←integral_add (hiF.const_mul _) (hiJ.const_mul _)]
  apply integral_mono_ae (hc.add hi) ((hiF.const_mul _).add (hiJ.const_mul _))
  filter_upwards with x
  have hD : divergence X x = inner ℝ (f x) (gradient χ x) := by
    change divergence (fun y => χ y • f y) x = _
    simpa only [hd,mul_zero,add_zero] using (divergence_test_products (hf.differentiable (by simp)) χ 0 x).1
  have h₁ : ‖curl3 X x‖ ≤ L*‖f x‖+‖curl3 f x‖ := by
    rw [cutoffTest_curl]; apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add ((norm_cross3_le ..).trans (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _)))
      ((mul_le_mul_of_nonneg_right (hχ x) (norm_nonneg _)).trans_eq (one_mul _))
  have h₂ : |divergence X x| ≤ L*‖f x‖ := by
    rw [hD,real_inner_comm]; exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _))
  have h₂' := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h₂)).mpr h₂
  rw [sq_abs] at h₂'
  change ‖curl3 X x‖^2+(divergence X x)^2 ≤ 3*L^2*‖f x‖^2+2*‖curl3 f x‖^2
  nlinarith only [h₂',(sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h₁)).mpr h₁,
    sq_nonneg (L*‖f x‖-‖curl3 f x‖)]

/-- The squared vertical derivative of the axial component is one summand of
the full Cartesian derivative energy. -/
theorem vertical_derivative_energy (X : Test (E 3)) :
    (∫ x, (spatialPartial 2 (fun y => X y 2) x)^2) ≤ (∫ x, ‖curl3 X x‖^2)+(∫ x, (divergence X x)^2) := by
  rw [←smooth_test_hodge]
  let D := fun i j => partialTest i (coordTest X j)
  have hn i j : 0 ≤ testPair (D i j) (D i j) := integral_nonneg (fun x => mul_self_nonneg _)
  change (∫ x, (D 2 2 x)^2) ≤ ∑ i : Fin 3, ∑ j : Fin 3, testPair (D i j) (D i j)
  simp only [pow_two]
  exact (Finset.single_le_sum (f := fun j => testPair (D 2 j) (D 2 j)) (fun j _ => hn 2 j) (Finset.mem_univ 2)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hn i j)) (Finset.mem_univ 2))

end Cowling.Weak
