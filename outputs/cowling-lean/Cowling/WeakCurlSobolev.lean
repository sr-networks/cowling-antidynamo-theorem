module

public import Cowling.WeakSpatialSmoothing
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Module
open scoped Topology NNReal ENNReal ContDiff
namespace Cowling.Weak

/-- A compact smooth field on physical space satisfies the integrated curl and
    divergence identity, including when it is obtained by cutting off a solenoidal field. -/
theorem smooth_test_hodge (f : Test (E 3)) :
    ∑ i : Fin 3, ∑ j : Fin 3, testPair (partialTest i (coordTest f j)) (partialTest i (coordTest f j)) =
      (∫ x, ‖curl3 f x‖^2)+(∫ x, (divergence f x)^2) := by
  let D := fun i j => partialTest i (coordTest f j)
  have hcross i j : testPair (D i i) (D j j) = testPair (D j i) (D i j) := by
    have h := testPair_partial i (coordTest f i) (D j j)
    have h' := testPair_partial j (coordTest f i) (D i j)
    change testPair _ (partialTest i (partialTest j _)) = _ at h
    rw [mixed_partialTest i j] at h
    linarith only [h,h']
  have hdiv : (∫ x, (divergence f x)^2) = ∑ i : Fin 3, ∑ j : Fin 3, testPair (D j i) (D i j) := by
    have heq x : (divergence f x)^2 = ∑ i : Fin 3, ∑ j : Fin 3, D i i x*D j j x := by
      change (∑ i : Fin 3, D i i x)^2 = _
      rw [pow_two,Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp_rw [heq]
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => test_product_integrable (D i i) (D j j)))]
    apply Finset.sum_congr rfl; intro i _
    rw [integral_finsetSum Finset.univ (fun j _ => test_product_integrable (D i i) (D j j))]
    exact Finset.sum_congr rfl (fun j _ => hcross i j)
  have hc : (∫ x, ‖curl3 f x‖^2) = ∫ x, inner ℝ (curlTest f x) (curlTest f x) := by
    simp only [curlTest_apply,real_inner_self_eq_norm_sq]
  rw [hc,integral_test_inner,hdiv]
  change (∑ i : Fin 3, ∑ j : Fin 3, testPair (D i j) (D i j)) =
    testPair (D 1 2-D 2 1) (D 1 2-D 2 1)+testPair (D 2 0-D 0 2) (D 2 0-D 0 2)+
    testPair (D 0 1-D 1 0) (D 0 1-D 1 0)+(∑ i : Fin 3, ∑ j : Fin 3, testPair (D j i) (D i j))
  simp only [Fin.sum_univ_three,testPair_sub_left,testPair_sub_right]; ring

/-- Integrated squared first derivatives of a smooth solenoidal test field
sum to the squared curl. All integrations take place in physical space. -/
theorem smooth_solenoidal_hodge (f : Test (E 3)) (hd : ∀ x, divergence f x = 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, testPair (partialTest i (coordTest f j)) (partialTest i (coordTest f j)) =
      ∫ x, ‖curl3 f x‖^2 := by
  simpa only [hd,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero,add_zero] using smooth_test_hodge f

/-- The pointwise operator norm of the Jacobian is bounded in terms of its
Cartesian entries. -/
theorem jacobian_entry_bound (f : Test (E 3)) (x : E 3) :
    ‖fderiv ℝ (f : E 3 → E 3) x‖^2 ≤ 3*∑ i : Fin 3, ∑ j : Fin 3, (partialTest i (coordTest f j) x)^2 := by
  let A := fderiv ℝ (f : E 3 → E 3) x
  let v := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
  have hA : ‖A‖ ≤ ∑ i : Fin 3, ‖A (v i)‖ := by
    apply A.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    intro z
    have he : z = ∑ i : Fin 3, z i • v i := by
      ext j; fin_cases j <;> simp [Fin.sum_univ_three,v,EuclideanSpace.single]
    calc
      ‖A z‖ = ‖∑ i : Fin 3, z i • A (v i)‖ := by conv_lhs => rw [he,map_sum]; simp only [map_smul]
      _ ≤ ∑ i : Fin 3, ‖z i • A (v i)‖ := norm_sum_le ..
      _ ≤ _ := by
        rw [Finset.sum_mul]; apply Finset.sum_le_sum
        intro i _; rw [norm_smul,mul_comm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z i) (norm_nonneg _)
  have hc i j : (A (v i)) j = partialTest i (coordTest f j) x := by
    let P : E 3 →L[ℝ] ℝ := EuclideanSpace.proj j
    have h := (P.hasFDerivAt.comp x (f.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
    change P (A (v i)) = fderiv ℝ (P ∘ (f : E 3 → E 3)) x (v i)
    rw [h]; rfl
  have hn i : ‖A (v i)‖^2 = ∑ j : Fin 3, (partialTest i (coordTest f j) x)^2 := by
    simp [norm3_sq,Fin.sum_univ_three,←hc]
  have hh := (sq_le_sq₀ (norm_nonneg A) ((norm_nonneg A).trans hA)).mpr hA
  change ‖A‖^2 ≤ _
  simp only [←hn,Fin.sum_univ_three] at hh ⊢
  nlinarith only [hh,sq_nonneg (‖A (v 0)‖-‖A (v 1)‖),sq_nonneg (‖A (v 0)‖-‖A (v 2)‖),
    sq_nonneg (‖A (v 1)‖-‖A (v 2)‖)]

theorem integral_norm_nat_pow {Y : Type*} [NormedAddCommGroup Y] {f : E 3 → Y}
    (hm : AEStronglyMeasurable f volume) {n : ℕ} (hn : 0 < n) :
    (lpNorm f (n : ENNReal) volume)^n = ∫ x, ‖f x‖^n := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hn.ne') (by simp) hm]
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast]
  rw [←Real.rpow_natCast,←Real.rpow_mul (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _))]
  rw [inv_mul_cancel₀ (by exact_mod_cast hn.ne'),Real.rpow_one]

/-- The homogeneous Sobolev inequality on all of three-space bounds the sixth
moment of a smooth compactly supported field by the cube of the
sum of its curl and divergence energies. The constant is independent of the support. -/
theorem smooth_test_sobolev :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Test (E 3),
      (∫ x, ‖f x‖^6) ≤ C*((∫ x, ‖curl3 f x‖^2)+(∫ x, (divergence f x)^2))^3 := by
  let S : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E 3)) 2
  refine ⟨27*(S:ℝ)^6,by positivity,?_⟩
  intro f
  let A := fderiv ℝ (f : E 3 → E 3)
  let D := fun i j => partialTest i (coordTest f j)
  have hA : Continuous A := (f.contDiff.continuous_fderiv (by simp))
  have hAc : HasCompactSupport A := f.hasCompactSupport.fderiv ℝ
  have hiA := hA.memLp_of_hasCompactSupport hAc (p := 2) (μ := volume)
  have hs := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure (E 3))
    (f.contDiff.of_le (by simp)) f.hasCompactSupport
    (p := 2) (p' := 6) (by norm_num) (by simp [finrank_euclideanSpace]) (by norm_num [finrank_euclideanSpace])
  have hnorm : lpNorm (f : E 3 → E 3) 6 volume ≤ (S:ℝ)*lpNorm A 2 volume := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hiA.eLpNorm_ne_top) hs
    simpa [S,A,lpNorm,ENNReal.toReal_mul] using h
  have hi i j : Integrable (fun x => (D i j x)^2) volume := by
    simpa only [pow_two] using test_product_integrable (D i j) (D i j)
  have hsum i := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  have hJac : (lpNorm A 2 volume)^2 ≤ 3*((∫ x, ‖curl3 f x‖^2)+(∫ x, (divergence f x)^2)) := by
    have h2 : (lpNorm A 2 volume)^2 = ∫ x, ‖A x‖^2 := by simpa using integral_norm_nat_pow (n := 2) hA.aestronglyMeasurable (by decide)
    rw [h2]
    calc
      _ ≤ ∫ x, 3*∑ i : Fin 3, ∑ j : Fin 3, (D i j x)^2 := by
        apply integral_mono ((memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hiA)
          ((integrable_finsetSum Finset.univ (fun i _ => hsum i)).const_mul 3)
        exact jacobian_entry_bound f
      _ = _ := by
        rw [integral_const_mul,←smooth_test_hodge f,integral_finsetSum Finset.univ (fun i _ => hsum i)]
        simp_rw [integral_finsetSum Finset.univ (fun j _ => hi _ j),pow_two,testPair,D]
  have h6 : (lpNorm (f : E 3 → E 3) 6 volume)^6 = ∫ x, ‖f x‖^6 := by
    simpa using integral_norm_nat_pow f.continuous.aestronglyMeasurable (n := 6) (by decide)
  rw [←h6]
  have h₁ := pow_le_pow_left₀ lpNorm_nonneg hnorm 6
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hJac 3) (pow_nonneg S.coe_nonneg 6)
  nlinarith only [h₁,h₂]

/-- The homogeneous Sobolev inequality on all of three-space bounds the sixth
moment of a smooth compactly supported solenoidal field by the cube of its
curl energy. The constant is independent of the support. -/
theorem smooth_curl_sobolev :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Test (E 3), (∀ x, divergence f x = 0) →
      (∫ x, ‖f x‖^6) ≤ C*(∫ x, ‖curl3 f x‖^2)^3 := by
  obtain ⟨C,hC,h⟩ := smooth_test_sobolev
  exact ⟨C,hC,fun f hd => by simpa only [hd,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero,add_zero] using h f⟩

/-- Truncating at a fixed positive field strength gives an estimate in terms of
the first moment and curl energy with constants independent of the field. -/
theorem smooth_curl_truncation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Test (E 3), (∀ x, divergence f x = 0) → ∀ h : ℝ, 0 < h →
      (∫ x, ‖f x‖^2) ≤ h*(∫ x, ‖f x‖)+C*(∫ x, ‖curl3 f x‖^2)^3/h^4 := by
  obtain ⟨C,hC,hs⟩ := smooth_curl_sobolev
  refine ⟨C,hC,?_⟩
  intro f hd h hh
  have hi (n : ℕ) (hn : n ≠ 0) : Integrable (fun x => ‖f x‖^n) volume :=
    (f.continuous.norm.pow n).integrable_of_hasCompactSupport (f.hasCompactSupport.norm.comp_left (g := fun z : ℝ => z^n) (zero_pow hn))
  have h₁ : Integrable (fun x => ‖f x‖) volume := f.continuous.norm.integrable_of_hasCompactSupport f.hasCompactSupport.norm
  calc
    _ ≤ ∫ x, h*‖f x‖+‖f x‖^6/h^4 := by
      apply integral_mono (hi 2 (by decide)) ((h₁.const_mul h).add ((hi 6 (by decide)).div_const _))
      intro x; let z := ‖f x‖
      change z^2 ≤ h*z+z^6/h^4
      rcases le_total z h with h₀|h₀
      · nlinarith only [mul_le_mul_of_nonneg_right h₀ (norm_nonneg (f x)),div_nonneg (pow_nonneg (norm_nonneg (f x)) 6) (by positivity : 0 ≤ h^4)]
      · have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le h₀ 4) (sq_nonneg z)
        have hz : z^2 ≤ z^6/h^4 := (le_div_iff₀ (pow_pos hh 4)).mpr (by nlinarith only [h'])
        linarith only [hz,mul_nonneg hh.le (norm_nonneg (f x))]
    _ ≤ _ := by
      rw [integral_add (h₁.const_mul _) ((hi 6 (by decide)).div_const _),integral_const_mul,integral_div]
      exact add_le_add (le_refl _) (div_le_div_of_nonneg_right (hs f hd) (by positivity))

end Cowling.Weak
